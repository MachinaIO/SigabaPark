import Definitions.Def_Foundations_Impl_ElGamal
import Theorems.Thm_Foundations_ElGamal_machines_exist
import Theorems.Thm_Foundations_ElGamal_reductions_exist
import Theorems.Thm_Foundations_OTP_shannonCipher_spec

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits L secK secS t k : ℕ) (h : Impl KDF.sig),
      P.Valid →
      KDF.WellDefined (ElGamal.kdfParams P secK L) h →
      KDF.SecureKDF (ElGamal.kdfParams P secK L) h →
      2 ^ (secBits + 6) * (C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L
        t h (OTP.impl secS L) ^ d) ≤ 2 ^ k →
      2 ^ (secBits + 6) * (C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L
        t h (OTP.impl secS L) ^ d) ≤ 2 ^ secK →
      2 ^ (secBits + 11) * P.q ^ 2 ≤ 2 ^ (2 * t) →
      ∃ u : Submission (PKESemSec { secBits := secBits, msgLens := {L} }) ElGamal.ddhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [ElGamal.ddhPremise P k] ∧
        u.N ≤ C * ElGamal.sizeX P { secBits := secBits, msgLens := {L} } secK secS L t h
          (OTP.impl secS L) ^ d ∧
        Spec (PKESemSec { secBits := secBits, msgLens := {L} }) ElGamal.ddhRegistry u := by
  obtain ⟨C₁, d₁, hm⟩ := Foundations.ElGamal.machines_exist
  obtain ⟨C₂, d₂, hr⟩ := Foundations.ElGamal.reductions_exist
  refine ⟨C₁ + C₂, d₁ + d₂, fun P secBits L secK secS t k h hv hWD hkdf h1 h2 h4 => ?_⟩
  set p : PKE.Params := { secBits := secBits, msgLens := {L} }
  set X := ElGamal.sizeX P p secK secS L t h (OTP.impl secS L) with hX
  have hX1 : 1 ≤ X := ElGamal.one_le_sizeX P p secK secS L t h _
  have le₁ : C₁ * X ^ d₁ ≤ (C₁ + C₂) * X ^ (d₁ + d₂) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hX1 (Nat.le_add_right _ _))
  have le₂ : C₂ * X ^ d₂ ≤ (C₁ + C₂) * X ^ (d₁ + d₂) :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hX1 (Nat.le_add_left _ _))
  obtain ⟨impl, st, hl, hc⟩ := hm P p secK secS L t h (OTP.impl secS L) hv
  have hred := (hr P p secK secS L t h (OTP.impl secS L) hv).mono le₂ le₂ le₂
  have hs := Foundations.OTP.shannonCipher_spec ElGamal.ddhRegistry secS L
  have hC : Cipher.Correct (OTP.params secS L) (OTP.impl secS L) := by
    have := hs.1 (0 : Fin 2) (fun d hd => by simp [OTP.shannonSubmission] at hd)
    simpa [ShannonCipher, OTP.shannonSubmission] using this
  have hP : Cipher.PerfectlySecure (OTP.params secS L) (OTP.impl secS L) := by
    have := hs.1 (1 : Fin 2) (fun d hd => by simp [OTP.shannonSubmission] at hd)
    simpa [ShannonCipher, OTP.shannonSubmission] using this
  have hpar := ElGamal.hpar_of_bits (F₃ := 0) (secS := secS) h1 h2 (by simp) h4
  simp only [Nat.cast_zero, zero_div, add_zero] at hpar
  exact ⟨ElGamal.submission p P impl _ k, rfl, rfl, le₁,
    ElGamal.spec_of_laws_perfect hv hl hWD hkdf hC hP hred hc hpar⟩
