import Definitions.Def_Foundations_ElGamal_Reduction

open SigabaNeo Foundations

theorem Foundations.ElGamalR.encHandlerKit_exists :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.EncHandlerKit P p secK secS zLen t h e c d) := by
  sorry
