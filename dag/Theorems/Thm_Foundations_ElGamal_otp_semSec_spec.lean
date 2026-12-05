import Definitions.Def_Foundations_Impl_ElGamal

open SigabaNeo Foundations

theorem Foundations.ElGamal.otp_semSec_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits L secK secS t k : ℕ) (h : Impl KDF.sig),
      P.Valid →
      KDF.WellDefined (ElGamal.kdfParams P secK L) h →
      KDF.SecureKDF (ElGamal.kdfParams P secK L) h →
      2 ^ (secBits + 6) * (C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L
        t h (OTP.impl secS L) ^ d) ≤ 2 ^ k →
      2 ^ (secBits + 6) * (C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L
        t h (OTP.impl secS L) ^ d) ≤ 2 ^ secK →
      2 ^ (secBits + 11) * P.q ^ 2 ≤ 2 ^ (2 * t) →
      ∃ u : Submission (PKESemSec { secBits := secBits, msgLens := {L} }) ElGamal.ddhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [ElGamal.ddhPremise P k] ∧
        u.N ≤ C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L t h
          (OTP.impl secS L) ^ d ∧
        Spec (PKESemSec { secBits := secBits, msgLens := {L} }) ElGamal.ddhRegistry u := by
  sorry
