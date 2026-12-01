import Definitions.Def_Foundations_CBCBatchHash

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.CBCFreshSchedule Foundations.CBCFreshCollision

open Classical in
theorem solution {n L Q : ℕ} (F : PMF (Block n → Block n)) (δ : ℝ) (hn : 0≤δ)
    (prf : ECBCTwoRates.advantage ((L+1)*Q) F δ) (D : PMF {S : Finset (Input n L) // S.card≤Q}) :
    prob (D.bind fun S => F.map fun g => decide (¬Set.InjOn (tag g) (S.val : Set (Input n L)))) (·=true) ≤
      δ+(Q:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(Q.choose 2:ℝ)/2^n := by
  classical
  apply HashPrediction.mix_le _ _ _ (by positivity)
  intro S
  by_cases space : L*Q<2^n
  · unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    simp only [Set.preimage,Set.mem_ofPred_eq,decide_eq_true_eq]
    exact ECBCSharp.sets F space δ prf S.val S.property
  · have one := CBCBatchHash.sat (Nat.le_of_not_gt space)
    apply (CarterWegman.prob_le_one _).trans
    linarith [show (0:ℝ)≤(Q.choose 2:ℝ)/2^n by positivity]
