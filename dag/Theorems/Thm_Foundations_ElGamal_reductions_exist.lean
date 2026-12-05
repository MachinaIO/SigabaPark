import Definitions.Def_Foundations_Impl_ElGamal

open SigabaNeo Foundations

theorem Foundations.ElGamal.reductions_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      ElGamal.Reductions P p secK secS zLen h e (NumberKit.expSampler P.q t)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d)
        (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) := by
  sorry
