import Definitions.Def_Foundations_ThresholdReductionSetupTape

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdElGamalFull Foundations.ThresholdReductionSetupTape

theorem Foundations.ThresholdReductionSetupTape.cpa_setup_precision_uniform  :
    ∀ {q N w : ℕ} [Fact q.Prime] {G Msg Ct K : Type} [CommGroup G],
      2*q≤2^w → ∀ (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)),
      L.card=p.threshold → ∀ (c : Foundations.ThresholdElGamalFull.Cipher G Msg Ct K) (g : G), g^q=1 →
      ∀ (A : Adversary L q G Msg Ct) (bit : Bool),
      (sharing w b (shamirRow p)).cost ≤ 1000000000000000000*(w+work w (w+b*p.threshold) N (b*p.threshold)+10)^3 ∧
      Probability.CloseTo (cpa w b p L c g A bit) (thresholdGame p L c g A bit)
        ((p.threshold:ENNReal)*((q:ENNReal)/2^b)) := by
  sorry
