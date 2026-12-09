import Definitions.Def_Foundations_BonehFranklinSampledCache

/-! Sampling loss for the three native stopped-simulator ports throughout an adaptive run. -/
namespace Foundations.BonehFranklin.BoundedPorts
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open scoped ENNReal

noncomputable def draw (P : CP) (idx t : ℕ) (i : Word) (s : State P) :=
  (BLSBoundedSampler.boundedFin P.val.q t).map fun v =>
    let z := IndexedCacheTape.update P idx i s.cache v
    (z.1,{s with cache:=z.2})

private theorem constant {α β : Type} (D : PMF α) (v : β) : D.map (fun _ => v)=PMF.pure v := PMF.map_const ..

theorem local_draw (P : CP) (idx t : ℕ) (i : Word) (s : State P) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t) (get P idx i s) (draw P idx t i s) := by
  cases hit : s.cache.lookup i with
  | some r =>
    simp only [IndexedSimulator.get,hit,draw,IndexedCacheTape.update,constant]
    exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  | none =>
    by_cases h : s.cache.length=idx
    · simp only [IndexedSimulator.get,hit,draw,IndexedCacheTape.update,h,if_true,constant]
      exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
    · simp only [IndexedSimulator.get,hit,draw,IndexedCacheTape.update,h,if_false]
      exact BLSOnlineLoss.map (BLSBoundedReduction.fin _ _) _

noncomputable def ports (P : CP) (p : IBE.Params) (d : Ticket)
    (extractKey : Fin P.val.q → Word) (enc : Word → PMF Word)
    (lookup : Word → State P → PMF (Option (Fin P.val.q) × State P)) (bit : Bool) (q : Fin 3 × Word) (s : State P) : PMF (Word × State P) :=
  if s.stopped then PMF.pure ([],s)
  else if q.1=2 then
    let st := record P true q.2 s
    if IBE.IsId p q.2 then (lookup q.2 st).map fun z => (point P d z.1,z.2)
    else PMF.pure ([],st)
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2∉s.native.targets then
      (lookup q.2 (record P false q.2 s)).map fun z => match z.1 with
        | none => ([],{z.2 with stopped:=true})
        | some r => (extractKey r,{z.2 with native:={s.native with keyed:=s.native.keyed++[q.2]}})
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed then
        let chosen := if bit then j else i
        (lookup chosen (record P false chosen s)).bind fun z => match z.1 with
          | some _ => PMF.pure ([],{z.2 with stopped:=true})
          | none => (enc (if bit then n else m)).map fun c =>
              (c,{z.2 with native:={s.native with challenged:=true,targets:=[i,j]}})
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)


private theorem bindDraw {α : Type} (P : CP) (idx t : ℕ) (i : Word) (s : State P)
    (F : Option (Fin P.val.q) × State P → PMF α) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((IndexedSimulator.get P idx i s).bind F) ((draw P idx t i s).bind F) := by
  simpa only [mul_one] using BLSOnlineLoss.bind (local_draw P idx t i s) (fun z => BLSOnlineLoss.same 1 le_rfl (F z))

theorem step (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (enc : Word → PMF Word) (idx t : ℕ) (b : Bool) (q : Fin 3 × Word) (s : State P) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      (dispatch P p d key enc idx b q s) (ports P p d key enc (draw P idx t) b q s) := by
  unfold dispatch ports
  by_cases stop : s.stopped <;> simp only [stop,if_true,if_false,Bool.false_eq_true] <;>
    try exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  by_cases pub : q.1=2
  · simp only [pub,if_true]
    by_cases id : IBE.IsId p q.2 <;> simp only [id,if_true,if_false]
    · exact BLSOnlineLoss.map (local_draw P idx t _ _) _
    · exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  simp only [pub,if_false]
  by_cases keyPort : q.1=0
  · simp only [keyPort,if_true]
    by_cases valid : IBE.IsId p q.2 ∧ q.2∉s.native.targets <;> simp only [valid,if_true,if_false]
    · exact BLSOnlineLoss.map (local_draw P idx t _ _) _
    · exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  simp only [keyPort,if_false]
  cases parse : IBE.parsePrivate q.2 with
  | none => exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  | some v =>
    rcases v with ⟨i,m,j,n⟩
    by_cases valid : s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
      IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed <;> simp only [valid,if_true,if_false]
    · exact bindDraw P idx t _ _ _
    · exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _

theorem adaptive (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (A : Machine 3) (idx t : ℕ) (b : Bool) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time) (experiment P p C d idx b A)
      (A.runWith (ports P p d (extraction P d) (body d C) (draw P idx t) b)
        (encodeTuple [IBE.paramsWord p,d.masterTwist]) {}) := by
  apply BLSOnlineLoss.interpret _ (BLSBoundedReduction.keep_le t) (Sum.elim (fun _ => 0) (fun _ => 1)) _ _ _
    (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time _).1
  rintro (n|q) s
  · exact BLSOnlineLoss.same _ (by simp) _
  · simpa only [Sum.elim_inr,pow_one,OracleComp.sumHandler,oracle] using step P p d _ _ idx t b q s

end Foundations.BonehFranklin.BoundedPorts
