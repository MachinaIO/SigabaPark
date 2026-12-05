import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_ElGamal_EncKitMain

open SigabaNeo Foundations

theorem solution :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.EncHandlerKit P p secK secS zLen t h e c d) :=
  Foundations.ElGamalE.encHandlerKit_exists'
