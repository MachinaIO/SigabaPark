import Definitions.Def_Foundations_CertifiedStream

open Foundations Foundations.CertifiedStream 


theorem solution (V : W → W → W → Prop) : ∀ (pk : W) (real forged : List Packet),
    real.length = forged.length → accepts V pk forged →
    real.map (fun p => (p.1,p.2.1)) ≠ forged.map (fun p => (p.1,p.2.1)) →
    ∃ pre : List Packet, ∃ old new : Packet, ∃ a b : List Packet,
      forged = pre ++ new::b ∧ (∃ rp : List Packet, real = rp ++ old::a ∧
        rp.map (fun p => (p.1,p.2.1)) = pre.map (fun p => (p.1,p.2.1))) ∧
      signedWord old.1 old.2.1 ≠ signedWord new.1 new.2.1 ∧
      V (lastKey pk pre) (signedWord new.1 new.2.1) new.2.2 := by
  exact Foundations.CertifiedStream.first_change V
