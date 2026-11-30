import Definitions.Def_Foundations_CramerShoup_CCAPolyE
import Definitions.Def_Foundations_CramerShoup_Correct
import Theorems.Thm_Foundations_CramerShoup_machines_exist
import Theorems.Thm_Foundations_CramerShoup_reductions_existC
import Theorems.Thm_Foundations_PKE_hybridReductions_exist_polyE

open SigabaNeo Foundations

theorem solution :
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
  obtain ⟨Km, dm, hm⟩ := Foundations.CramerShoup.machines_exist
  obtain ⟨Kr, dr, hr⟩ := Foundations.CramerShoup.reductions_existC
  obtain ⟨Kh, dh, e, hh⟩ := Foundations.PKE.hybridReductions_exist_polyE
  refine ⟨Km + Kr * (Kh * (Km + 2) ^ dh) + Kh * (Km + 2) ^ dh + 1, dm + dr + (dm + 1) * dh, e - 1 + 1, by omega, ?_⟩
  intro C t k secK zLen hv hK hWD hlen hmsg hC hct hdig hHWD hM hddh htcr hkdf hs c1 c2 c3 c4 c5 c6
  have hS : 1 ≤ CramerShoup.sizeCS C t := by unfold CramerShoup.sizeCS; omega
  have hq1 : 1 ≤ C.P.q := hv.2.1.one_lt.le
  obtain ⟨impl, st, hl, hcost⟩ := hm C t hv
  have hcost' : PKE.cost impl ≤ Km * CramerShoup.sizeCS C t ^ dm := hcost
  have hD : ∀ a ∈ (NumberKit.expSampler C.P.q t).support, a < C.P.q := by
    intro a ha
    rw [NumberKit.expSampler, PMF.support_map] at ha
    obtain ⟨r, -, rfl⟩ := ha
    exact Nat.mod_lt _ (by omega)
  have hDc := NumberKit.expSampler_le hq1 t
  -- the hybrid factor
  have hsz : C.p.secBits + (encFinset C.p.msgLens).length + PKE.cost impl + 1 ≤
      (Km + 2) * CramerShoup.sizeCS C t ^ (dm + 1) := by
    have h1 : C.p.secBits + (encFinset C.p.msgLens).length ≤ CramerShoup.sizeCS C t := by
      unfold CramerShoup.sizeCS; omega
    have h2 : CramerShoup.sizeCS C t ≤ CramerShoup.sizeCS C t ^ (dm + 1) := by
      calc CramerShoup.sizeCS C t = CramerShoup.sizeCS C t ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hS (by omega)
    have h3 : Km * CramerShoup.sizeCS C t ^ dm ≤ Km * CramerShoup.sizeCS C t ^ (dm + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS (by omega))
    have h4 : 1 ≤ CramerShoup.sizeCS C t ^ (dm + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hhyb : ∀ A : Machine 2, ∀ j < A.time, ∃ B : Machine 2, PKE.HybLaw C.p impl A j B ∧
      B.cost ≤ (Kh * (Km + 2) ^ dh * CramerShoup.sizeCS C t ^ ((dm + 1) * dh)) * A.cost ^ (e - 1 + 1) := by
    intro A j hj
    obtain ⟨B, hB, hBc⟩ := hh C.p impl A j hj
    have hp : A.cost ^ e ≤ A.cost ^ (e - 1 + 1) :=
      Nat.pow_le_pow_right (by unfold Machine.cost; omega) (by omega)
    refine ⟨B, hB, hBc.trans (Nat.mul_le_mul ?_ hp)⟩
    calc Kh * (C.p.secBits + (encFinset C.p.msgLens).length + PKE.cost impl + 1) ^ dh
        ≤ Kh * ((Km + 2) * CramerShoup.sizeCS C t ^ (dm + 1)) ^ dh :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz _)
      _ = Kh * (Km + 2) ^ dh * CramerShoup.sizeCS C t ^ ((dm + 1) * dh) := by
          rw [mul_pow, ← pow_mul]; ring
  have hred : ∀ B : Machine 2, ∃ (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1)
      (Bs : Machine 2),
      (∀ b, CramerShoup.DDHLaw C b B (NumberKit.expSampler C.P.q t) (Bd b)) ∧
      (∀ b, CramerShoup.TCRLaw C b B (NumberKit.expSampler C.P.q t) (Bt b)) ∧
      (∀ b, CramerShoup.KDFLaw C b B (NumberKit.expSampler C.P.q t) (Bk b)) ∧
      CramerShoup.CipherLaw C B (NumberKit.expSampler C.P.q t) Bs ∧
      (∀ b, (Bd b).cost ≤ (Kr * CramerShoup.sizeCS C t ^ dr) * B.cost) ∧
      (∀ b, (Bt b).cost ≤ (Kr * CramerShoup.sizeCS C t ^ dr) * B.cost) ∧
      (∀ b, (Bk b).cost ≤ (Kr * CramerShoup.sizeCS C t ^ dr) * B.cost) ∧
      Bs.cost ≤ (Kr * CramerShoup.sizeCS C t ^ dr) * B.cost := by
    intro B
    obtain ⟨h1, h2, h3, Bs, hBs, cBs⟩ := hr C t hv hmsg hM B
    choose Bd hBd cBd using h1
    choose Bt hBt cBt using h2
    choose Bk hBk cBk using h3
    exact ⟨Bd, Bk, Bt, Bs, hBd, hBt, hBk, hBs, cBd, cBt, cBk, cBs⟩
  have hNF : (Kr * CramerShoup.sizeCS C t ^ dr) *
      (Kh * (Km + 2) ^ dh * CramerShoup.sizeCS C t ^ ((dm + 1) * dh)) ≤
      (Km + Kr * (Kh * (Km + 2) ^ dh) + Kh * (Km + 2) ^ dh + 1) *
        CramerShoup.sizeCS C t ^ (dm + dr + (dm + 1) * dh) := by
    have e : (Kr * CramerShoup.sizeCS C t ^ dr) *
        (Kh * (Km + 2) ^ dh * CramerShoup.sizeCS C t ^ ((dm + 1) * dh)) =
        (Kr * (Kh * (Km + 2) ^ dh)) * CramerShoup.sizeCS C t ^ (dr + (dm + 1) * dh) := by
      rw [pow_add]; ring
    rw [e]
    exact CramerShoup.poly_le hS (by omega) (by omega)
  have hF : Kh * (Km + 2) ^ dh * CramerShoup.sizeCS C t ^ ((dm + 1) * dh) ≤
      (Km + Kr * (Kh * (Km + 2) ^ dh) + Kh * (Km + 2) ^ dh + 1) *
        CramerShoup.sizeCS C t ^ (dm + dr + (dm + 1) * dh) :=
    CramerShoup.poly_le hS (by omega) (by omega)
  have hM1 : 1 ≤ (Km + Kr * (Kh * (Km + 2) ^ dh) + Kh * (Km + 2) ^ dh + 1) *
      CramerShoup.sizeCS C t ^ (dm + dr + (dm + 1) * dh) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (pow_ne_zero _ (by omega)))
  refine ⟨impl, CramerShoup.correct_of_laws C hv hK hWD hlen hmsg hC hct hl hD,
    CramerShoup.ccaSecure_of_parts_polyE C hv hK hWD hlen hdig hHWD hM hl hD hDc hddh htcr hkdf hs
      hNF hM1 hF c1 c2 c3 c4 c5 c6 hred hhyb,
    hcost'.trans (CramerShoup.poly_le hS (by omega) (by omega))⟩
