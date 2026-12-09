import Definitions.Def_Foundations_ElGamal_Reduction

open SigabaNeo Foundations

theorem Foundations.ElGamalR.fwdHandlerKit_exists :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.FwdHandlerKit P p secK secS zLen t h e c d) := by
  sorry
