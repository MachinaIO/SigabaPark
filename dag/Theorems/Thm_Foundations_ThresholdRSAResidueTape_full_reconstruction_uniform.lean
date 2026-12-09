import Definitions.Def_Foundations_ThresholdRSAResidueTape

open SigabaNeo SigabaNeo.Lattices.Algo Foundations Foundations.ThresholdRSAResidueTape

theorem Foundations.ThresholdRSAResidueTape.full_reconstruction_uniform (rp : RSA.Params) (n : ℕ) [NeZero n] (i j : Fin 3) :
    (algorithm rp n i j).M.cost ≤ overhead rp ∧ ∀ p q : ℕ, n=p*q → RSA.Admissible rp →
      (p,q)∈RSA.primePairs rp.primeBits rp.e → i≠j → ∀ (a : ZMod n) (u v : ℤ),
      let w := 2*rp.primeBits
      let ct := a^rp.e
      let sk := ThresholdRSAThree.keys (ThresholdRSAThreeResidues.inverseExp p q rp.e) u v
      (algorithm rp n i j).M.run (input w ct.val (ThresholdRSAThreeResidues.respond ct (sk i))
        (ThresholdRSAThreeResidues.respond ct (sk j)))=PMF.pure (toBits w a.val) := by
  sorry
