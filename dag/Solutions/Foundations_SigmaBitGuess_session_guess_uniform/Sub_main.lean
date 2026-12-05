import Definitions.Def_Foundations_SigmaBitGuess

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.SigmaBitGuess
open scoped ENNReal

/-- Lemma 19.6 session guessing. The smallest sufficient binary width incurs a loss of at most twice the number of sessions and admits a uniform quadratic sampler. -/
theorem solution {O : Type} (r : ℕ) (positive : 0<r) (D : PMF O)
    (pick : O → Option (Fin r)) :
    let w := (r-1).size
    r ≤ 2^w ∧ 2^w ≤ 2*r ∧ (∀ i j : Fin r, toBits w i.val=toBits w j.val ↔ i=j) ∧
    trial w r D pick true=(D.map (fun o => (pick o).isSome) true)*(2^w : ℝ≥0∞)⁻¹ ∧
    (SigmaORView.coins w).M.cost ≤ GGMHM.KM*(3*w+2)^2 := by
  exact Foundations.SigmaBitGuess.bounded_loss r positive D pick
