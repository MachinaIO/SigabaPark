import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.IID.Birthday

open Foundations Cslib.Probability.PMF

theorem solution {α : Type} [Fintype α] [Nonempty α] (k : ℕ) :
    let n : ℝ := Fintype.card α
    let col := prob (iid (uniformOfFintype α) k) (fun samples => ¬ Function.Injective samples)
    (1 - Real.exp (-(k * (k-1) / (2*n))) ≤ col) ∧
    (min ((k : ℝ)*(k-1)/(4*n)) 0.63 ≤ col) ∧
    (2*k ≤ Fintype.card α + 2 → col ≤ 1 - Real.exp (-(k*(k-1)/n))) := by
  exact ⟨one_sub_exp_neg_le_iid_not_injective _ k, min_le_iid_not_injective _ k,
    fun h => iid_uniformOfFintype_not_injective_le_one_sub_exp_neg h⟩
