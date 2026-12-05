import Definitions.Def_Foundations_Impl_GGM_Secure

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (ell secBits' t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) (hell : ell ≤ 2 ^ t1) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        GGM.IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 ∧
        PRF.WellFormed (GGM.prfParams p ell secBits') impl ∧
        ∀ F e : ℕ, (∀ A : Machine 1, ∃ B : Machine,
            GGM.ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
              B.cost ≤ F * A.cost ^ e) →
          PRG.Secure p g → 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * F ≤ 2 ^ p.secBits →
          PRF.Secure (GGM.prfParams p ell secBits') impl :=
  GGM.secure_of_reduction_machines p ell secBits' t1 hn hell
