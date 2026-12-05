import Definitions.Def_Foundations_PreimageSigmaProtocol

open Foundations.PreimageSigma
variable {G H : Type} [CommGroup G] [Fintype G] [CommGroup H]

/-- Theorem 19.12. Honest transcripts are accepting, distinct accepting challenges extract a preimage, and simulation is exact under uniform group sampling. -/
theorem solution (f : G →* H) (N : ℕ) (hb : N ≤ (Nat.card G*Nat.card H).minFac) :
    (homP f N).Correct ∧ (homP f N).Sound ∧ (homP f N).HVZK := by
  exact hom_laws f N hb
