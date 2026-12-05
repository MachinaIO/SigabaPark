import Definitions.Def_Foundations_ElGamal_Assemble
import Theorems.Thm_Foundations_ElGamalR_fetchKit_exists
import Theorems.Thm_Foundations_ElGamalR_encHandlerKit_exists
import Theorems.Thm_Foundations_ElGamalR_fwdHandlerKit_exists
import Theorems.Thm_Foundations_ElGamalR_preDDHKit_exists
import Theorems.Thm_Foundations_ElGamalR_preKDFKit_exists

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      ElGamal.Reductions P p secK secS zLen h e (NumberKit.expSampler P.q t)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) := by
  obtain ⟨cF, ⟨FK⟩⟩ := ElGamalR.fetchKit_exists
  obtain ⟨cE, dE, hE⟩ := ElGamalR.encHandlerKit_exists
  obtain ⟨cW, dW, hW⟩ := ElGamalR.fwdHandlerKit_exists
  obtain ⟨cP, dP, hP⟩ := ElGamalR.preDDHKit_exists
  obtain ⟨cQ, dQ, hQ⟩ := ElGamalR.preKDFKit_exists
  exact ElGamalR.reductions_of_kits FK StreamCipher.postKit cE dE cW dW cP dP cQ dQ
    fun P p secK secS zLen t h e hv =>
      ⟨hE P p secK secS zLen t h e hv, hW P p secK secS zLen t h e hv,
        hP P p secK secS zLen t h e hv, hQ P p secK secS zLen t h e hv⟩
