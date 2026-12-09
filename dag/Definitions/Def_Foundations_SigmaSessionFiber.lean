import Definitions.Def_Foundations_SigmaSessionInitCost
import Definitions.Def_Foundations_SigmaMultiExtract

/-! Charge a selected session using the success density of its entire
one-coordinate fibre. The old challenge remains part of the serialized job. -/
namespace Foundations.SigmaSessionFiber
open SigabaNeo Cslib SigmaSchedule SigmaSessionCoupling
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] {B : ℕ}
abbrev Tape (C : Type) (B : ℕ) := Fin B → C
noncomputable def rate (ok : Tape C B → Fin B → Bool) (h : Tape C B) (j : Fin B) : ℝ :=
  (accepted ok h j).card / (Fintype.card C : ℝ)
noncomputable def pay (K : ℕ) (ok : Tape C B → Fin B → Bool) (h : Tape C B) (j : Fin B) :=
  price K (Fintype.card C) (rate ok h j)

theorem local_price (K : ℕ) (hk : K≤Fintype.card C) (ok : Tape C B → Fin B → Bool) (j : Fin B) :
    avg (fun h => if ok h j then pay K ok h j else 0) ≤ 2 := by
  rw [refresh j]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  have e : avg (fun a => if ok (Function.update h j a) j then pay K ok (Function.update h j a) j else 0)=
      rate ok h j * pay K ok h j := by
    rw [rate,←avg_mem]
    apply avg_congr
    intro a
    simp [accepted,rate,pay,Function.update_idem]
  rw [e]
  exact (prices K _ hk Fintype.card_pos _ (rate ok h j) (by unfold rate;positivity) (by linarith [show 0≤1/(Fintype.card C:ℝ) by positivity])).2.1

theorem total_price (K : ℕ) (hk : K≤Fintype.card C) (ok : Tape C B → Fin B → Bool) :
    avg (fun h => ∑ j,if ok h j then pay K ok h j else 0) ≤ 2*B := by
  rw [avg,Finset.expect_sum_comm]
  calc _ ≤ ∑ _ : Fin B,(2:ℝ) := Finset.sum_le_sum (fun j _ => local_price K hk ok j)
       _ = _ := by simp [mul_comm]

theorem retry_hit (ok : Tape C B → Fin B → Bool) (h : Tape C B) (j : Fin B) :
    rate ok h j - 1/(Fintype.card C:ℝ) ≤
      avg (fun a => if a≠h j ∧ ok (Function.update h j a) j then (1:ℝ) else 0) := by
  have e : avg (fun a => if a≠h j ∧ ok (Function.update h j a) j then (1:ℝ) else 0)=
      (((accepted ok h j).erase (h j)).card:ℝ)/Fintype.card C := by
    simpa [accepted] using avg_mem ((accepted ok h j).erase (h j)) 1
  rw [e,rate,←sub_div,div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α:=C))]
  have l := Finset.card_le_card (Finset.subset_insert (h j) (accepted ok h j))
  by_cases hm : h j∈accepted ok h j
  · rw [Finset.card_erase_of_mem hm,Nat.cast_sub (Finset.card_pos.mpr ⟨_,hm⟩)]
    simp
  · rw [Finset.erase_eq_of_notMem hm];linarith

end Foundations.SigmaSessionFiber
