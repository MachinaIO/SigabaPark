import Definitions.Def_Foundations_Impl_ElGamal

open SigabaNeo Foundations

theorem Foundations.ElGamal.machines_exist :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      ∃ (impl : Impl PKE.sig) (st : ℕ → List Bool),
        ElGamal.Laws P p (ElGamal.kdfParams P secK zLen) h
          (ElGamal.cipherParams secS zLen p.msgLens) e impl (NumberKit.expSampler P.q t) st ∧
        PKE.cost impl ≤ C * ElGamal.sizeX P p secK secS zLen t h e ^ d := by
  sorry
