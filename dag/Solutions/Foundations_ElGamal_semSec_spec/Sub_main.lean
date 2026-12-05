import Definitions.Def_Foundations_Impl_ElGamal
import Theorems.Thm_Foundations_ElGamal_machines_exist
import Theorems.Thm_Foundations_ElGamal_reductions_exist

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t k : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      KDF.WellDefined (ElGamal.kdfParams P secK zLen) h →
      KDF.SecureKDF (ElGamal.kdfParams P secK zLen) h →
      Cipher.Correct (ElGamal.cipherParams secS zLen p.msgLens) e →
      Cipher.SemanticallySecure (ElGamal.cipherParams secS zLen p.msgLens) e →
      2 ^ (p.secBits + 6) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ k →
      2 ^ (p.secBits + 6) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ secK →
      2 ^ (p.secBits + 5) * (C * ElGamal.sizeX P p secK secS zLen t h e ^ d) ≤ 2 ^ secS →
      2 ^ (p.secBits + 11) * P.q ^ 2 ≤ 2 ^ (2 * t) →
      ∃ u : Submission (PKESemSec p) ElGamal.ddhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [ElGamal.ddhPremise P k] ∧
        u.N ≤ C * ElGamal.sizeX P p secK secS zLen t h e ^ d ∧
        Spec (PKESemSec p) ElGamal.ddhRegistry u := by
  obtain ⟨C₁, d₁, hm⟩ := Foundations.ElGamal.machines_exist
  obtain ⟨C₂, d₂, hr⟩ := Foundations.ElGamal.reductions_exist
  refine ⟨C₁ + C₂, d₁ + d₂, fun P p secK secS zLen t k h e hv hWD hkdf hC hss h1 h2 h3 h4 => ?_⟩
  set X := ElGamal.sizeX P p secK secS zLen t h e with hX
  have hX1 : 1 ≤ X := ElGamal.one_le_sizeX P p secK secS zLen t h e
  have le₁ : C₁ * X ^ d₁ ≤ (C₁ + C₂) * X ^ (d₁ + d₂) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hX1 (Nat.le_add_right _ _))
  have le₂ : C₂ * X ^ d₂ ≤ (C₁ + C₂) * X ^ (d₁ + d₂) :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hX1 (Nat.le_add_left _ _))
  obtain ⟨impl, st, hl, hc⟩ := hm P p secK secS zLen t h e hv
  have hred := (hr P p secK secS zLen t h e hv).mono le₂ le₂ le₂
  exact ⟨ElGamal.submission p P impl _ k, rfl, rfl, le₁,
    ElGamal.spec_of_laws hv hl hWD hkdf hC hss hred hc (ElGamal.hpar_of_bits h1 h2 h3 h4)⟩
