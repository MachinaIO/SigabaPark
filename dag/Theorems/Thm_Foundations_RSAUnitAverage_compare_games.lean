import Definitions.Def_Foundations_RSAUnitAverage

open SigabaNeo Cslib Foundations Foundations.RSA Foundations.RSAHashBridge Foundations.RSATDF Foundations.RSAUnitAverage

theorem Foundations.RSAUnitAverage.compare_games (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (A B : Machine)
    (hu : ∀ pq ∈ primePairs rp.primeBits rp.e, ∀ x<pq.1*pq.2,x.Coprime (pq.1*pq.2) →
      gain rp A (pq.1*pq.2) x ≤ gain rp B (pq.1*pq.2) x)
    (hf : ∀ pq ∈ primePairs rp.primeBits rp.e, ∀ x<pq.1*pq.2,¬ x.Coprime (pq.1*pq.2) →
      gain rp B (pq.1*pq.2) x = 1) :
    A.solveProb (instances rp h) ≤ B.solveProb (rsaInstances rp) := by
  sorry
