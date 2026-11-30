import Definitions.Def_Foundations_RSARevealBound

open Foundations Foundations.RSARevealMask RevealInversion
variable {I G : Type} [DecidableEq I] [Fintype I] [CommGroup G] [Fintype G] [DecidableEq G]

theorem solution (Q e : ℕ) (A : Strategy I G G) (t : ℕ) (root : G)
    (hQ : ∀ (xs : I → G) i x l, run A (fun j => (xs j)^e) (fun j => some (xs j)) t [] =
      some ((i,x),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    (∑ xs : I → G, if (real (·^e) A t xs).isSome then (1 : ℝ) else 0) ≤
    (2.72 : ℝ)*(Q+1) * ((∑ u, ∑ z, success Q e A t root u z) /
      (Fintype.card (I → Fin (Q+1)) : ℝ)) := by
  exact Foundations.RSARevealMask.unit_bound Q e A t root hQ
