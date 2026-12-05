import Definitions.Def_Foundations_CramerShoup_CCA

open SigabaNeo Foundations

theorem Foundations.CramerShoup.ccaSecure_spec_polyEC :
    ∃ K d e : ℕ, 0 < e ∧ ∀ (C : CramerShoup.Comp) (t k secK zLen : ℕ), C.P.Valid →
      C.pK = ElGamal.kdfParams C.P secK zLen → KDF.WellDefined C.pK C.h →
      C.pC.keyLen = C.pK.zLen → C.pC.msgLens = C.p.msgLens → AE.Correct C.pC C.e →
      (∀ k m c, c ∈ (AE.enc C.pC C.e k m).support → c.length ≤ C.ctLen) →
      2 ^ C.pH.digestLen ≤ C.P.q → TCRHash.WellDefined C.pH C.hH →
      (∀ a b : ℕ, a < C.P.q → b < C.P.q →
        TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b])) →
      DLog.ddh.HardAt C.P k → TCRHash.TargetCollisionResistant C.pH C.hH →
      KDF.SecureKDF C.pK C.h → AE.OneCCASecure C.pC C.e →
      2 ^ ((e + 2) * C.p.secBits + 7) * (K * CramerShoup.sizeCS C t ^ d) ≤ 2 ^ k →
      2 ^ ((e + 2) * C.p.secBits + 7) * (K * CramerShoup.sizeCS C t ^ d) ≤ 2 ^ C.pH.secBits →
      2 ^ ((e + 2) * C.p.secBits + 7) * (K * CramerShoup.sizeCS C t ^ d) ≤ 2 ^ C.pK.secBits →
      2 ^ ((e + 2) * C.p.secBits + 6) * (K * CramerShoup.sizeCS C t ^ d) ≤ 2 ^ C.pC.secBits →
      2 ^ (C.p.secBits + 8) * C.P.q ≤ 2 ^ t →
      2 ^ ((e + 1) * C.p.secBits + 9) * (K * CramerShoup.sizeCS C t ^ d) ≤ C.P.q →
      ∃ impl : Impl PKE.sig, PKE.Correct C.p impl ∧ PKE.CCASecure C.p impl ∧
        PKE.cost impl ≤ K * CramerShoup.sizeCS C t ^ d := by
  sorry
