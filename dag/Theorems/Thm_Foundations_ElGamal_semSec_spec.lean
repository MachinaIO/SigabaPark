import Definitions.Def_Foundations_Impl_ElGamal

open SigabaNeo Foundations

theorem Foundations.ElGamal.semSec_spec :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t k : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      KDF.WellDefined (ElGamal.kdfParams P secK zLen) h →
      KDF.SecureKDF (ElGamal.kdfParams P secK zLen) h →
      Cipher.Correct (ElGamal.cipherParams secS zLen p.msgLens) e →
      Cipher.SemanticallySecure (ElGamal.cipherParams secS zLen p.msgLens) e →
      2 ^ (p.secBits + 6) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ k →
      2 ^ (p.secBits + 6) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ secK →
      2 ^ (p.secBits + 5) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ secS →
      2 ^ (p.secBits + 11) * P.q ^ 2 ≤ 2 ^ (2 * t) →
      ∃ u : Submission (PKESemSec p) ElGamal.ddhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [ElGamal.ddhPremise P k] ∧
        u.N ≤ C * ElGamal.sizeX P p secK secS zLen t h e ^ d ∧
        Spec (PKESemSec p) ElGamal.ddhRegistry u := by
  sorry
