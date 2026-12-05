import Definitions.Def_Foundations_Impl_RSAHashUnitBridge

open SigabaNeo Foundations Foundations.RSA Foundations.RSAHashBridge

theorem Foundations.RSAHashBridge.unit_inversion (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (B : Machine) :
    B.solveProb (instances rp h) ≤ 4*B.solveProb (rsaInstances rp) := by
  sorry
