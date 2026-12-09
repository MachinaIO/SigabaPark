import Definitions.Def_Foundations_CramerShoup_Bound

open SigabaNeo Foundations

theorem Foundations.CramerShoup.reductions_existC :
    ∃ K d : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      C.pC.msgLens = C.p.msgLens →
      (∀ a b : ℕ, a < C.P.q → b < C.P.q →
        TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b])) →
      ∀ A : Machine 2,
        (∀ b, ∃ B : Machine, CramerShoup.DDHLaw C b A (NumberKit.expSampler C.P.q t) B ∧
          B.cost ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d * A.cost) ∧
        (∀ b, ∃ B : Machine 1, CramerShoup.TCRLaw C b A (NumberKit.expSampler C.P.q t) B ∧
          B.cost ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d * A.cost) ∧
        (∀ b, ∃ B : Machine, CramerShoup.KDFLaw C b A (NumberKit.expSampler C.P.q t) B ∧
          B.cost ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d * A.cost) ∧
        (∃ B : Machine 2, CramerShoup.CipherLaw C A (NumberKit.expSampler C.P.q t) B ∧
          B.cost ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d * A.cost) := by sorry
