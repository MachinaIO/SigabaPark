import Definitions.Def_Foundations_GrayMixedWire

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.GrayParallelMAC Foundations.GrayPaddedRisk Foundations.GrayMixedWire

theorem solution {n T : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (hn : 0<n) (last : Fin (2^n)) (hl : T/n<last.val) (mask : e (gray n last.val)=X⁻¹)
    (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ) (bound : ∀ f,(transcript f a).2.length≤Q) :
    prob (Probability.PMF.uniformOfFintype (Block n → Block n))
      (fun g => ∃ q ∈ (transcript (fun q : Relay.WordLe T => GrayParallelMAC.tag e X hn g q.val) a).2,
        key (GrayMixedSeed.inner e g) (wire hn q)=(false,0)) ≤
      ((((T/n+1)*Q+1).choose 2 : ℝ)+((Q+1).choose 2:ℝ))/2^n := by
  exact rawRisk e X hn last hl mask a Q bound
