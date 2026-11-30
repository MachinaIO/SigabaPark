import Definitions.Def_Foundations_Impl_LeftoverKDF

open SigabaNeo Foundations Cslib.Probability

theorem Foundations.LeftoverKDF.squared_advantage (p : KDF.Params) (H : LeftoverKDF.Hash p)
    (E : LeftoverKDF.Evaluator p H) (hu : IsTwoUniversal (PMF.uniformOfFintype p.xSet) H)
    (A : Machine) :
    4 * (KDF.kdfProb p (LeftoverKDF.impl E) false A - KDF.kdfProb p (LeftoverKDF.impl E) true A)^2 *
      p.ySet.card ≤ (2 : ℝ)^p.zLen := by
  sorry
