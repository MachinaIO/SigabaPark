import Definitions.Def_Foundations_ThresholdReductionSetupTape

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing Foundations.ThresholdReductionSetupTape

theorem solution  :
    ∀ {q N w : ℕ} [Fact q.Prime] {G Msg Ct K D : Type} [CommGroup G] [DecidableEq D],
      2*q≤2^w → ∀ (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)), L.card=p.threshold →
      ∀ (c : ThresholdElGamalFull.Cipher G Msg Ct K) (tag : G → D → G) (valid : ThresholdGSReduction.CT G Ct → D → Bool)
        (g : G), (∀ v : G, v^q=1) → ∀ (A : ThresholdGSReduction.Adv q L G Msg Ct D) (bit : Bool),
      (sharing w b (shamirRow p)).cost ≤ 1000000000000000000*(w+work w (w+b*p.threshold) N (b*p.threshold)+10)^3 ∧
      Probability.CloseTo (gs w b p L c tag valid g A bit) (ThresholdGSReduction.threshold p L c tag valid g A bit)
        ((p.threshold:ENNReal)*((q:ENNReal)/2^b)) := by
  intro q N w inst G Msg Ct K D group dec hw b p L hL c tag valid g hg A bit
  exact ⟨sharing_cost ..,gs_close hw b p L hL c tag valid g hg A bit⟩
