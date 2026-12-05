import Definitions.Def_Foundations_GrayAlignedBudget

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.GrayChecksumGame Foundations.GrayAlignedMode Foundations.GrayAlignedBudget

theorem Foundations.GrayAlignedBudget.high_index_security {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (last : Fin (2^n)) (high : 2^n≤2*last.val) (mask : e (GrayParallelMAC.gray n last.val)=X⁻¹)
    (F : PMF (Block n → Block n)) (a : Tree (Message n L) (Block n)) (Q : ℕ)
    (cap : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Message n L → Block n)
    let win := fun (D : PMF (Block n → Block n)) => prob D (fun g => (transcript g (test e X a)).1=true)
    (∀ g,(transcript g (test e X a)).2.length≤(L+1)*Q+1) ∧
    |prob F (fun g => (transcript (aligned e X g) a).1=true)-prob V (fun f => (transcript f a).1=true)| ≤
      |win F-win U|+((((L+1)*Q+1).choose 2 : ℝ)+(Q.choose 2:ℝ))/2^n := by
  sorry
