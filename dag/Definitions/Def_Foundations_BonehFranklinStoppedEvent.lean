import Definitions.Def_Foundations_BonehFranklinLocatedAbort

/-! # Native adaptive ROM challenge events in the stopped simulator
Keep the final output, both native identity lists, challenge flag,
first-lookup history and both ROM logs. Averaging over the reserved hash
scalar recovers these observations jointly. Accepting only non-aborted
completed paths amounts to testing the guessed identity in this history.
-/
namespace Foundations.BonehFranklin.StoppedEvent
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)
abbrev Summary := Word × IBE.GameState × List Word × List Word × List Word

def nativeView (t : Guessing.Trace) : Summary :=
  (t.1,t.2.1,Guessing.history t,t.2.2.schemeLog,t.2.2.publicLog)
def view {P : CP} (z : Word × IndexedSimulator.State P) : Summary :=
  (z.1,z.2.native,LocatedAbort.history z.2.cache,z.2.schemeLog,z.2.publicLog)
def plainView (P : CP) (t : Word × IBE.GameState × IndexPrivacy.Log (ReservedIndex.Plain P)) : Summary :=
  (t.1,t.2.1,(t.2.2.1.map Prod.fst).reverse,t.2.2.2)
def hiddenView (P : CP) (t : Word × IBE.GameState × IndexPrivacy.Log (ReservedIndex.Hidden P)) : Summary :=
  (t.1,t.2.1,(t.2.2.1.2.map Prod.fst).reverse,t.2.2.2)
theorem keys (P : CP) (idx : ℕ) (xs : ReservedIndex.Plain P) :
    (ReservedIndex.marks P idx xs).map Prod.fst=xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x;simp [ReservedIndex.marks,ih]

theorem agreement (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool) (A : Machine 3) :
    (privacyExp P.val p C b A).map nativeView =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (NativePorts.trial P p C idx b β k.1 k.2 A).map view := by
  rw [privacyExp,PMF.map_bind]
  congr 1;funext k
  let input := encodeTuple [IBE.paramsWord p,P.val.encTwist k.1]
  let D := A.runWith (Adaptive.reply P.val p C (IndexPrivacy.hash P p (ReservedIndex.plain P)) b k.1 k.2) input ({},[],[],[])
  have n := congrArg (PMF.map nativeView) (IndexPrivacy.public_run P p C b k.1 k.2 A input)
  have proj (t : Word × IBE.GameState × IndexPrivacy.Log (ReservedIndex.Plain P)) :
      nativeView ((Prod.map id (Prod.map id (IndexPrivacy.toROM P))) t)=plainView P t := by
    simp [nativeView,plainView,Guessing.history,IndexPrivacy.toROM,List.map_map,Function.comp_def]
  rw [PMF.map_comp] at n
  rw [show nativeView ∘ Prod.map id (Prod.map id (IndexPrivacy.toROM P))=plainView P from funext proj] at n
  have pl := n
  have j := congrArg (PMF.map (hiddenView P)) (IndexPrivacy.indexed P p C b idx k.1 k.2 A input)
  simp only [PMF.map_bind,PMF.map_comp,IndexPrivacy.liftRel,IndexPrivacy.packLog] at j
  have pack (t : Word × IBE.GameState × IndexPrivacy.Log (ReservedIndex.Plain P)) :
      (ReservedIndex.pack P idx t.2.2.1).map
        (fun v => hiddenView P (t.1,t.2.1,v,t.2.2.2))=PMF.pure (plainView P t) := by
    cases he : ReservedIndex.special P idx t.2.2.1 with
    | none =>
      simp only [ReservedIndex.pack,he,PMF.map_comp,Function.comp_def,hiddenView,plainView,keys]
      exact PMF.map_const ..
    | some v => simp [ReservedIndex.pack,he,hiddenView,plainView,keys]
  change D.bind (fun t => (ReservedIndex.pack P idx t.2.2.1).map
    (fun v => hiddenView P (t.1,t.2.1,v,t.2.2.2))) = _ at j
  simp_rw [pack] at j
  rw [←pl]
  apply j.trans
  congr 1;funext β
  have eq := ProbOracleComp.runWith_map_state _ _ (NativePorts.project P β) (NativePorts.step P p C idx b β k.1 k.2)
    (A.machine.runOracle A.time input) {}
  have he := congrArg (PMF.map (hiddenView P)) eq
  rw [PMF.map_comp] at he
  exact he.symm

def selected (b : Bool) (t : Summary) := t.2.1.targets[if b then 1 else 0]?
def selectedAt (idx : ℕ) (b : Bool) (t : Summary) : Prop := ∃ i, selected b t=some i ∧ t.2.2.1[idx]?=some i

noncomputable def stopped (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool)
    (β : S P) (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) :=
  A.runWith (dispatch P p (NativePorts.pointTicket P β) (fun r => NativePorts.refKey P a β (some r))
    (NativePorts.refEnc P C u β none) idx b) (encodeTuple [IBE.paramsWord p,P.val.encTwist u]) {}

theorem restricted (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool)
    (β : S P) (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (E : Summary → Prop)
    (legal : ∀ t, E t → ∃ i, selected b t=some i) :
    (stopped P p C idx b β u a A).toOuterMeasure {z | z.2.stopped=false ∧ E (view z)} =
      ((NativePorts.trial P p C idx b β u a A).map view).toOuterMeasure {t | selectedAt idx b t ∧ E t} := by
  classical
  let T := NativePorts.trial P p C idx b β u a A
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro z
  by_cases he : E (view z)
  · obtain ⟨i,hi⟩ := legal _ he
    have live (active : z.2.stopped=false) : stopped P p C idx b β u a A z=T z :=
      (CompletedPorts.adaptive P p (NativePorts.pointTicket P β) idx b (NativePorts.refKey P a β)
        (NativePorts.refEnc P C u β) A _ z active).symm
    have hm : selectedAt idx b (view z) ↔ (LocatedAbort.history z.2.cache)[idx]?=some i := by
      unfold selectedAt;rw [hi];simp [view]
    by_cases hz : z∈T.support
    · have test := LocatedAbort.located P p (NativePorts.pointTicket P β) idx b (NativePorts.refKey P a β)
        (NativePorts.refEnc P C u β) A _ z hz i hi
      by_cases pass : z.2.stopped=false
      · have ok := hm.mpr (test.mp pass)
        simp [Set.indicator,pass,he,ok,live pass,T]
      · have no := mt (test.mpr ∘ hm.mp) pass
        simp [Set.indicator,pass,he,no]
    · have hzero := (PMF.apply_eq_zero_iff ..).mpr hz
      by_cases pass : z.2.stopped=false <;> simp [Set.indicator,pass,he,T,live,hzero] at *
  · simp [Set.indicator,he]

end Foundations.BonehFranklin.StoppedEvent
