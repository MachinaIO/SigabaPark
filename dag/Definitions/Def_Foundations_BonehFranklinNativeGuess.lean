import Definitions.Def_Foundations_BonehFranklinStoppedEvent

/-! # Exact guessed-event mass for the online stopped privacy game
Draw the index before setup. On challenge-bearing transcripts the true
online stops on marked extraction and unmarked challenge give exactly
one surviving index. This includes internal and public ROM lookups and
all queries after the challenge. Encryption here still draws its header
at the successful challenge.
-/
namespace Foundations.BonehFranklin.NativeGuess
open SigabaNeo Cslib IndexedSimulator StoppedEvent
open ROM (Word)
open scoped ENNReal

noncomputable def game (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) :=
  (Probability.PMF.uniformOfFintype (Fin (A.time+1))).bind fun j =>
    (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
      stopped P p C j.val b β k.1 k.2 A

theorem unique_history {P : CP} (j : ℕ) (c : Cache P) (h : LocatedAbort.ordered j c) :
    (LocatedAbort.history c).Nodup := by
  unfold LocatedAbort.history
  rw [List.nodup_reverse]
  induction c with
  | nil => simp
  | cons x c ih => cases x;exact List.nodup_cons.mpr ⟨h.1,ih h.2.2⟩

theorem unique_native (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (t : Guessing.Trace) (ht : t∈(privacyExp P.val p C b A).support) : (Guessing.history t).Nodup := by
  have mem : nativeView t∈((privacyExp P.val p C b A).map nativeView).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩
  rw [agreement P p C 0 b A] at mem
  obtain ⟨k,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨β,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hm
  obtain ⟨z,hz,he⟩ := (PMF.mem_support_map_iff ..).mp hm
  have g := ProbOracleComp.runWith_invariant
    (CompletedPorts.reply P p (NativePorts.pointTicket P β) 0 b (NativePorts.refKey P k.2 β) (NativePorts.refEnc P C k.1 β))
    (fun s => LocatedAbort.ordered 0 s.cache ∧ LocatedAbort.disjoint s.native)
    (fun q s hs w t ht => LocatedAbort.good_step P p _ 0 b _ _ q s hs (w,t) ht)
    (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,P.val.encTwist k.1])) {}
    (by simp [LocatedAbort.ordered,LocatedAbort.disjoint]) z.1 z.2 hz
  have h := congrArg (fun v : Summary => v.2.2.1) he
  change LocatedAbort.history z.2.cache=Guessing.history t at h
  exact h ▸ unique_history 0 z.2.cache g.1

theorem event (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (E : Summary → Prop) (legal : ∀ t, E t → ∃ i, selected b t=some i) :
    prob (game P p C b A) (fun z => z.2.stopped=false ∧ E (view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (nativeView t)) / (A.time+1 : ℕ) := by
  classical
  let D := privacyExp P.val p C b A
  let U := Probability.PMF.uniformOfFintype (Fin (A.time+1))
  let ev (j : Fin (A.time+1)) := {t : Summary | selectedAt j.val b t ∧ E t}
  have same (j : Fin (A.time+1)) :
      ((setup P.val).bind (fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        stopped P p C j.val b β k.1 k.2 A)).toOuterMeasure {z | z.2.stopped=false ∧ E (view z)} =
        (D.map nativeView).toOuterMeasure (ev j) := by
    rw [show D.map nativeView=_ from agreement P p C j.val b A]
    simp only [PMF.toOuterMeasure_bind_apply]
    apply tsum_congr;intro k;apply congrArg
    apply tsum_congr;intro β;apply congrArg
    exact restricted P p C j.val b β k.1 k.2 A E legal
  have loc (j : Fin (A.time+1)) (t : Guessing.Trace) (ht : t∈D.support) :
      selectedAt j.val b (nativeView t) ↔ Guessing.locate A.time b t=some j := by
    have nd := unique_native P p C b A t ht
    cases hi : Guessing.selected b t with
    | none => simp [selectedAt,selected,nativeView,Guessing.locate,Guessing.selected] at hi ⊢;simp [hi]
    | some i =>
      have hsel : selected b (nativeView t)=some i := hi
      rw [selectedAt,hsel]
      simp only [Option.some.injEq,exists_eq_left']
      rw [Guessing.locate,hi]
      change (Guessing.history t)[j.val]?=some i ↔
        (if h : i∈Guessing.history t ∧ (Guessing.history t).idxOf i<A.time+1 then
          some (⟨(Guessing.history t).idxOf i,h.2⟩ : Fin (A.time+1)) else none)=some j
      by_cases ok : i∈Guessing.history t ∧ (Guessing.history t).idxOf i<A.time+1
      · rw [dif_pos ok];simp only [Option.some.injEq,Fin.ext_iff]
        constructor
        · intro hit
          obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
          rw [←eq,nd.idxOf_getElem]
        · intro eq
          have hj := List.idxOf_lt_length_iff.mpr ok.1
          rw [←eq,List.getElem?_eq_getElem hj,List.getElem_idxOf]
      · rw [dif_neg ok];simp only [reduceCtorEq,iff_false]
        intro hit
        obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
        apply ok
        exact ⟨List.mem_of_getElem? hit,by rw [←eq,nd.idxOf_getElem];exact j.isLt⟩
  have mass : (game P p C b A).toOuterMeasure {z | z.2.stopped=false ∧ E (view z)} =
      (Guessing.game A.time b D).toOuterMeasure {o | ∃ t, o=some t ∧ E (nativeView t)} := by
    rw [game,Guessing.game,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
    apply tsum_congr;intro j
    rw [same j,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply]
    apply congrArg;apply tsum_congr;intro t
    by_cases ht : t∈D.support
    · by_cases h : selectedAt j.val b (nativeView t)
      · have pass := (loc j t ht).mp h
        rcases t with ⟨w,st,rs⟩
        simp [ev,Set.indicator,h,pass]
      · simp [ev,Set.indicator,h,mt (loc j t ht).mpr h]
    · simp [Set.indicator,(PMF.apply_eq_zero_iff ..).mpr ht]
  exact (congrArg ENNReal.toReal mass).trans
    (GuessClock.event P.val p C b A (fun t => E (nativeView t)) (fun t h => legal _ h))
end Foundations.BonehFranklin.NativeGuess
