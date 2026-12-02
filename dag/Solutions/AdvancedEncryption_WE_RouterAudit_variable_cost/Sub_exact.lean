import Definitions.Def_RouterBlockAssumption
import Mathlib

theorem solution {ι : Type} (s : Finset ι) (B : ι → SigabaNeo.Machine) (gap : ι → ℝ)
    (adv : ℝ) (h : ℕ) (hard : RouterBlockCandidate.singleBlock128.HardAt () h)
    (exactGap : ∀ i ∈ s, gap i ^ 2 ≤ (RouterBlockCandidate.singleBlock128.problem ()).gain (B i))
    (tel : |adv| ≤ ∑ i ∈ s, |gap i|) :
    (2:ℝ)^h * adv^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((B i).cost : ℝ) := by
  have sqtel := mul_self_le_mul_self (abs_nonneg adv) tel
  rw [← sq, sq_abs, ← sq] at sqtel
  have cauchy : (∑ i ∈ s, |gap i|)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (gap i)^2 := by
    simpa only [sq_abs] using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |gap i|))
  have budgets : ∑ i ∈ s, (2:ℝ)^h * (gap i)^2 ≤ ∑ i ∈ s, ((B i).cost : ℝ) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    exact (mul_le_mul_of_nonneg_left (exactGap i hi) (by positivity)).trans (hard (B i))
  calc
    (2:ℝ)^h * adv^2 ≤ (2:ℝ)^h * ((s.card : ℝ) * ∑ i ∈ s, (gap i)^2) :=
      mul_le_mul_of_nonneg_left (sqtel.trans cauchy) (by positivity)
    _ = (s.card : ℝ) * ∑ i ∈ s, (2:ℝ)^h * (gap i)^2 := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left budgets (Nat.cast_nonneg _)
