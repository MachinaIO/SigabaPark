import Definitions.Def_Foundations_Cascade_ClosedReduction

open SigabaNeo Foundations

theorem solution :
    ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' t1 : ℕ) (f : Impl PRF.sig)
      (F' : List Bool → List Bool → List Bool),
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Cascade.ReductionLaw (NMAC.prfP secBits kappa n) ell secBits' F' t1
            (Nat.log 2 A.time + 1) A B ∧
          B.cost ≤ c * ((secBits + secBits' + kappa + n + ell + t1 + 1) * PRF.cost f * A.cost) ^ e := by
  exact Cascade.ClosedReduction.uniform
