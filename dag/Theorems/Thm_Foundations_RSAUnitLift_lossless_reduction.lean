import Definitions.Def_Foundations_RSAUnitLift

open SigabaNeo Cslib Foundations Foundations.RSAUnitPrepare Foundations.RSAUnitLift

theorem Foundations.RSAUnitLift.lossless_reduction (rp : RSA.Params) (h : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (ha : RSA.Admissible rp) (A : Machine) :
    let bs := Finset.range (2^rp.primeBits)
    let B := (reduce rp bs A).M
    B.cost ≤ overhead rp bs A.cost ∧
    A.solveProb (RSAHashBridge.instances rp h) ≤ B.solveProb (RSA.rsaInstances rp) ∧
    ∀ k : ℕ, (∀ M : Machine, WinBits k M.cost (M.solveProb (RSA.rsaInstances rp))) →
      (2:ℝ)^k * A.solveProb (RSAHashBridge.instances rp h) ≤ overhead rp bs A.cost := by
  sorry
