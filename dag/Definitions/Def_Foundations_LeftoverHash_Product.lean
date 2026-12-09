import Definitions.Def_Foundations_Impl_LeftoverKDF
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Leftover hashing of independent sources with one public key

All coordinates use the same deterministic evaluator. Its machine cost is
charged once for each of the independent source samples.
-/

namespace Foundations.LeftoverHash
open SigabaNeo Cslib Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal

noncomputable def hashed {p : KDF.Params} {H : LeftoverKDF.Hash p} (E : LeftoverKDF.Evaluator p H)
    (s : p.xSet) (μ : PMF p.ySet) : PMF (Fin p.zLen → Bool) :=
  μ.bind fun x => (KDF.eval p (LeftoverKDF.impl E) s x).map fun w i => w.getD i.val false

theorem hashed_eq {p : KDF.Params} {H : LeftoverKDF.Hash p} (E : LeftoverKDF.Evaluator p H)
    (s : p.xSet) (μ : PMF p.ySet) : hashed E s μ = μ.map (H s) := by
  unfold hashed
  rw [← PMF.bind_pure_comp]
  congr 1
  funext x
  rw [LeftoverKDF.eval_eq,PMF.pure_map]
  congr 1
  funext i
  simp [List.getD,List.getElem?_ofFn,Function.comp_def]

noncomputable def joint {p : KDF.Params} {m : ℕ}
    (f : p.xSet → Fin m → PMF (Fin p.zLen → Bool)) :=
  (Probability.PMF.uniformOfFintype p.xSet).bind fun k => (Probability.PMF.pi (f k)).map (k, ·)

theorem product_bound (p : KDF.Params) (H : LeftoverKDF.Hash p) (E : LeftoverKDF.Evaluator p H)
    (m : ℕ) (sources : Fin m → PMF p.ySet) (γ α : ℝ) (ε : ℝ≥0∞)
    (hu : IsUniversalHash (Probability.PMF.uniformOfFintype p.xSet) H ε) (hε : ε ≠ ⊤)
    (hα : (2:ℝ)^p.zLen * ε.toReal ≤ 1+α)
    (hγ : ∀ i x, (sources i x).toReal ≤ γ) :
    dist (joint (p := p) (fun k i => hashed E k (sources i)))
        (joint (p := p) (m := m) (fun _ _ => Probability.PMF.uniformOfFintype _)) ≤
      m * (Real.sqrt ((2:ℝ)^p.zLen * γ + α) / 2) := by
  classical
  unfold joint
  simp only [hashed_eq]
  apply (Probability.PMF.dist_bind_pair_pi_le_sum _ _ _).trans
  have each (i : Fin m) := hu.leftover_hash hε (sources i)
  have hCard : (Fintype.card (Fin p.zLen → Bool) : ℝ) = 2^p.zLen := by simp
  have single (i : Fin m) := (Probability.PMF.collisionProbability_le_of_mass_le (sources i) (hγ i))
  calc
    _ ≤ ∑ _ : Fin m, Real.sqrt ((2:ℝ)^p.zLen * γ + α) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (show
        Fintype.card (Fin p.zLen → Bool) * (Probability.PMF.collisionProbability (sources i) + ε.toReal) - 1 ≤
          (2:ℝ)^p.zLen * γ + α by
            rw [hCard,mul_add]
            linarith [mul_le_mul_of_nonneg_left (single i) (show 0 ≤ (2:ℝ)^p.zLen by positivity)])) (by norm_num))
      simpa only [seededHash,PMF.map_comp,Function.comp_def] using each i
    _ = _ := by simp

end Foundations.LeftoverHash
