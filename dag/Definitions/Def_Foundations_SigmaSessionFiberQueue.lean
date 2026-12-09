import Definitions.Def_Foundations_SigmaSessionFiber
import Definitions.Def_Foundations_SigmaReplayFixedWidth

/-! Couple the physical initialized queue directly to the uniform original
challenge tape. Jobs carry the old challenge. Averaging over that coordinate
pays for it even when the selected slots are mutually dependent. -/
namespace Foundations.SigmaSessionFiberQueue
open SigabaNeo Cslib SigmaSessionInitTape SigmaReplayClosedQueue SigmaSessionCoupling SigmaReplayPrices
open SigmaReplayPaid SigmaReplayCutoff SigmaReplayLoop SigmaReplayQueue SigmaSessionFiber SigmaSchedule
open scoped ENNReal
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
abbrev W := List Bool
def rows {B : ℕ} (ok : Tape C B → Fin B → Bool) (enc : Tape C B × Fin B ↪ W) (h : Tape C B) :=
  List.ofFn fun j => (ok h j,enc (h,j))

theorem list_credit {B : ℕ} (c : W → ℝ≥0∞) (ok : Tape C B → Fin B → Bool)
    (enc : Tape C B × Fin B ↪ W) (h : Tape C B) :
    credit c (selected (rows ok enc h))=∑ j,if ok h j then c (enc (h,j)) else 0 := by
  have aux (xs : List Row) : credit c (selected xs)=
      (xs.map (fun r => if r.1 then c r.2 else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨b,w⟩ := x
      cases b
      · simpa [selected,credit] using ih
      · simpa [selected,credit] using congrArg (c w + ·) ih
  rw [aux,rows,List.map_ofFn,List.sum_ofFn];rfl

theorem coupling (p : Params) (hp : 0<p.slots) (hk : p.clock≤Fintype.card C)
    (ok : Tape C p.slots → Fin p.slots → Bool) (enc : Tape C p.slots × Fin p.slots ↪ W)
    (wide : ∀ k,(enc k).length=p.base.j)
    (width : ∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1)
    (replay : ∀ h j,ok h j=true → ((kernel p (enc (h,j))).map Prod.fst true).toReal =
      avg (fun a => if a≠h j ∧ ok (Function.update h j a) j then (1:ℝ) else 0)) :
    avg (fun h => (p.clock * mean ((SigmaSessionInitCost.pipeline p).run (inp (rows ok enc h)))
      (fun w => busy (decode (encodeTuple [w])))).toReal) ≤ 2*p.slots := by
  classical
  let N := Fintype.card C
  let val := fun k : Tape C p.slots × Fin p.slots => if ok k.1 k.2 then ENNReal.ofReal (pay p.clock ok k.1 k.2) else (p.clock:ℝ≥0∞)
  let charge := Function.extend enc val (fun _ => (p.clock:ℝ≥0∞))
  have co (k) : charge (enc k)=val k := enc.injective.extend_apply .. 
  have pos (h) (j : Fin p.slots) : 0≤rate ok h j := by unfold rate; positivity
  have hb (h j) (yes : ok h j=true) := prices p.clock N hk Fintype.card_pos (rate ok h j) _ (pos h j)
    (show rate ok h j-1/(N:ℝ)≤((kernel p (enc (h,j))).map Prod.fst true).toReal by
      rw [replay h j yes];exact retry_hit ..)
  have bound (w : W) : (p.clock:ℝ≥0∞)≤charge w ∨ 1≤((kernel p w).map Prod.fst true)*charge w := by
    by_cases existsK : ∃ k,enc k=w
    · obtain ⟨⟨h,j⟩,rfl⟩ := existsK
      rw [co]
      by_cases yes : ok h j=true
      · simp only [val,yes,ite_true]
        rcases (hb h j yes).2.2 with high|low
        · left;simpa [pay,N] using ENNReal.ofReal_le_ofReal high
        · right
          have e := ENNReal.ofReal_le_ofReal low
          rw [ENNReal.ofReal_one,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))] at e
          exact e
      · left;simp [val,yes]
    · left;simp [charge,Function.extend,existsK]
  apply le_trans (Finset.expect_le_expect (g:=fun h => ∑ j, if ok h j then pay p.clock ok h j else 0) ?_)
    (total_price p.clock hk ok)
  intro h _
  let rs := rows ok enc h
  have len : rs.length=p.slots := List.length_ofFn
  have wr : ∀ r∈rs,r.2.length=p.base.j := by
    intro r hr;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr;exact wide _
  let ws := selected rs
  let s := SigmaSessionQueue.load p.slots p.base.j p.width ws
  have cap : ws.length≤p.slots := len ▸ (List.length_filterMap_le .. : ws.length≤rs.length)
  have packed := SigmaSessionQueue.packed p.slots p.base.j p.width ws cap (by
    intro w hw
    obtain ⟨⟨b,v⟩,hr,e⟩ := List.mem_filterMap.mp hw
    cases b <;> simp at e
    subst w;exact wr _ hr)
  have z := terminal p.clock p.base.j p.width (kernel p) charge bound p.clock le_rfl s ws packed.2
    (by rw [packed.1.2.1,Nat.mul_comm p.slots];exact Nat.mul_le_mul_left _ cap)
    (by rwa [packed.1.1])
  rw [SigmaSessionInitCost.execution p hp _ len wr width]
  simp only [mean,Probability.PMF.tsum_map_mul]
  change (p.clock*mean (iterate _ p.clock s) (fun v => busy (decode (framed v)))).toReal≤_
  simp only [decode_framed]
  have cr := list_credit charge ok enc h
  change credit charge ws=_ at cr
  rw [cr] at z
  simp only [co] at z
  have finite (j : Fin p.slots) : (if ok h j then val (h,j) else 0) ≠ ⊤ := by split <;> simp_all [val]
  have r := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => finite j)) z
  rw [ENNReal.toReal_sum (fun j _ => finite j)] at r
  apply r.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all only [val,ite_true,ENNReal.toReal_zero]
  exact ENNReal.toReal_ofReal (hb h j (by assumption)).1

def retryLaw (p : Params)
    (ok : Tape C p.slots → Fin p.slots → Bool) (enc : Tape C p.slots × Fin p.slots ↪ W)
 : Prop :=
  ∀ h j,ok h j=true → ((kernel p (enc (h,j))).map Prod.fst true).toReal =
      avg (fun a => if a≠h j ∧ ok (Function.update h j a) j then (1:ℝ) else 0)
def busyBound (p : Params)
    (ok : Tape C p.slots → Fin p.slots → Bool) (enc : Tape C p.slots × Fin p.slots ↪ W)
 : Prop :=
    avg (fun h => (p.clock * mean ((SigmaSessionInitCost.pipeline p).run (inp (rows ok enc h)))
      (fun w => busy (decode (encodeTuple [w])))).toReal) ≤ 2*p.slots
theorem bundled (p : Params) (hp : 0<p.slots) (hk : p.clock≤Fintype.card C)
    (ok : Tape C p.slots → Fin p.slots → Bool) (enc : Tape C p.slots × Fin p.slots ↪ W)
    (wide : ∀ k,(enc k).length=p.base.j)
    (width : SigmaReplayFixedWidth.Aligned p.base.R (p.width+1))
    (retry : retryLaw p ok enc) : busyBound p ok enc := coupling p hp hk ok enc wide width retry

end Foundations.SigmaSessionFiberQueue
