import Definitions.Def_Foundations_CramerShoup_Bound

open SigabaNeo Foundations

theorem Foundations.CramerShoup.machines_exist :
    ∃ K d : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      ∃ (impl : Impl PKE.sig) (st : ℕ → CramerShoup.Rest → List Bool),
        CramerShoup.Laws C impl (NumberKit.expSampler C.P.q t) st ∧
        PKE.cost impl ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d := by sorry
