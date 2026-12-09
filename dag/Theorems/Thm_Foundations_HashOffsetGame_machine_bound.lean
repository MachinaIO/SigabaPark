import Definitions.Def_Foundations_HashOffsetGame

open Foundations Foundations.HashPrediction Foundations.HashOffsetGame SigabaNeo

theorem Foundations.HashOffsetGame.machine_bound (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (h : UHF.EpsDUF (params k lens n ε) I) (he : 0 ≤ ε)
    (m : Msg lens) (f : ZMod (2^n) → Msg lens × ZMod (2^n)) :
    let N := n+(I.machine UHF.Alg.hash).time
    2*(UHF.cost I + (HashOffsetTape.machine n N).cost) ≤
      2*(UHF.cost I + HashOffsetTape.budget n N) ∧
    prob (game k n lens ε I m f) (· = true) ≤ (ε : ℝ) := by
  sorry
