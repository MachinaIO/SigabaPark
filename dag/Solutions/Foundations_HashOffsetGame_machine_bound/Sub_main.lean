import Definitions.Def_Foundations_HashOffsetGame

open Foundations Foundations.HashPrediction Foundations.HashOffsetGame SigabaNeo

theorem solution (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF (params k lens n ε) I) (he : 0 ≤ ε)
    (m : Msg lens) (f : ZMod (2^n) → Msg lens × ZMod (2^n)) :
    let N := n+(I.machine UHF.Alg.hash).time
    2*(UHF.cost I + (HashOffsetTape.machine n N).cost) ≤
      2*(UHF.cost I + HashOffsetTape.budget n N) ∧
    prob (game k n lens ε I m f) (· = true) ≤ (ε : ℝ) := by
  dsimp only
  refine ⟨Nat.mul_le_mul_left 2 (Nat.add_le_add_left (HashOffsetTape.cost_le ..) _),?_⟩
  rw [exact_law]
  exact residue_bound _ I h he m f
