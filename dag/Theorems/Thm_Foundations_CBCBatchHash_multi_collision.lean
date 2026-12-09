import Definitions.Def_Foundations_CBCBatchHash

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.CBCFreshSchedule Foundations.CBCFreshCollision

open Classical in
theorem Foundations.CBCBatchHash.multi_collision {n L Q : ℕ} (F : PMF (Block n → Block n)) (δ : ℝ) (hn : 0≤δ)
    (prf : ECBCTwoRates.advantage ((L+1)*Q) F δ) (D : PMF {S : Finset (Input n L) // S.card≤Q}) :
    prob (D.bind fun S => F.map fun g => decide (¬Set.InjOn (tag g) (S.val : Set (Input n L)))) (·=true) ≤
      δ+(Q:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(Q.choose 2:ℝ)/2^n := by
  sorry
