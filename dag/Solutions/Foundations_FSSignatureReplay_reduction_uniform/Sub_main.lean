import Definitions.Def_Foundations_FSSignatureReplay

open Foundations SigabaNeo Cslib
open Foundations.SigmaProtocol Foundations.FSSignatureReplay Cslib.OracleComp Cslib.Crypto.Protocols.ROMSignature
open scoped ENNReal

theorem solution {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) {Coins : Type} (first : PMF Coins) (A : Coins → Client p) (samples : Coins → List (Sample p)) (ss : SpecialSound R p I) (Q : ℕ) (hs : ∀ s, IsCostBounded hashCost (A s) Q) :
    ((signatureGame ps p I y first A samples) true).toReal ≤ (Q+1 : ℕ)/(2:ℝ)^p.chalLen +
      √((Q+1 : ℕ)*((invert ps p I y first A samples Q).toOuterMeasure
          {v | ∃ w, v=some w ∧ R.IsWitWord w y}).toReal) := by
  exact FSSignatureReplay.inversion ps p I y first A samples ss Q hs
