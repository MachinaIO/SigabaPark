import Definitions.Def_Foundations_CramerShoup_Decrypt
import Definitions.Def_Foundations_CramerShoup_Assemble

open SigabaNeo Foundations

theorem solution :
    ∃ K d : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      ∃ (impl : Impl PKE.sig) (st : ℕ → CramerShoup.Rest → List Bool),
        CramerShoup.Laws C impl (NumberKit.expSampler C.P.q t) st ∧
        PKE.cost impl ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d :=
  CSM.assemble CSM.decryptM CSM.det_decryptM CSM.bounded_decryptM CSM.run_decryptM
