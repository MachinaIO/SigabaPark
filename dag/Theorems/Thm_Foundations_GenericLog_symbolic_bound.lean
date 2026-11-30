import Definitions.Def_Foundations_GenericLog

open Foundations SigabaNeo

theorem Foundations.GenericLog.symbolic_bound {F : Type} [Field F] [Fintype F] [DecidableEq F] (T : ℕ) (D : PMF (Finset (Polynomial F) × F))
    (h : ∀ r ∈ D.support, r.1.card ≤ 3*T+2 ∧ ∀ f ∈ r.1, f.natDegree ≤ 1) :
    GenericLog.symbolicGame D true ≤ (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / Fintype.card F := by
  sorry
