import Definitions.Def_Foundations_CramerShoup_RedLocalLaws
import Definitions.Def_Foundations_CramerShoup_RedTCRLaw
import Definitions.Def_Foundations_CramerShoup_RedAELaw

open SigabaNeo Foundations

open Foundations.CSM

theorem solution :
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
          AE.cost C.e + 1) ^ d * A.cost) := by
  obtain ⟨K,d,bounds⟩ := RedTables.uniform
  refine ⟨K,d,?_⟩
  intro C t hv hd hm A
  obtain ⟨ddh,tcr,kdf,ae⟩ := bounds C t A
  exact ⟨fun b => ⟨_,LocalLaws.ddh C b t A hv hd,ddh b⟩,
    fun b => ⟨_,TCRProof.law C b t A hv hd hm,tcr b⟩,
    fun b => ⟨_,LocalLaws.kdf C b t A hv hd,kdf b⟩,
    ⟨_,AEProof.law C t A hv hd,ae⟩⟩
