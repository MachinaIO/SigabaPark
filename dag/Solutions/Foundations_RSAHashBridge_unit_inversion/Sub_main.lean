import Definitions.Def_Foundations_Impl_RSAHashUnitBridge

open SigabaNeo Foundations Foundations.RSA Foundations.RSAHashBridge

theorem solution (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (B : Machine) :
    B.solveProb (instances rp h) ≤ 4*B.solveProb (rsaInstances rp) := by
  exact solve_le rp h B
