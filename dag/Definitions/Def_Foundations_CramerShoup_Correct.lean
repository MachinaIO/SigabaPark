import Definitions.Def_Foundations_CramerShoup_Game0

/-!
# The Cramer–Shoup scheme `E_CS`: correctness

Boneh–Shoup (v0.6), Section 12.5.3 (p. 489): "decryption undoes encryption". For an
implementation with the laws of `E_CS` (`Def_Foundations_Impl_CramerShoup`) over a valid group,
with exponents below `q`, a well-defined KDF with `ℓ`-bit outputs (`ℓ` the cipher's key length), a
correct cipher (`AE.Correct`) with the scheme's message space whose ciphertexts have at most
`ctLen` bits, `D(sk, E(pk, m)) = m` with probability `1` (`correct_of_laws`, the proposition `0` of
`PKECCA`): the check `z' = f'(v, w, ρ)` passes by projectivity (`h12E_mul`), the recomputed
`z = v^σ w^τ` is `h^β` (`hE_mul`), so `H` gives the same key, and `D_s` undoes `E_s`.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

theorem bind_eq_pure_of_support {X Y : Type} (μ : PMF X) (f : X → PMF Y) (y : Y)
    (h : ∀ x ∈ μ.support, f x = PMF.pure y) : μ.bind f = PMF.pure y := by
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]

/-- `D_s(k, c) = m` for a ciphertext `c` of `E_s(k, m)` under a correct cipher. -/
theorem dec_eq_pure_of_correct (hC : AE.Correct C.pC C.e) {k m c : List Bool}
    (hk : k.length = C.pC.keyLen) (hm : Cipher.IsMsg C.pC m) (hc : c ∈ (AE.enc C.pC C.e k m).support) :
    AE.dec C.pC C.e k c = PMF.pure ([true], m) := by
  have h1 := hC k m hk hm
  unfold AE.decryptLaw at h1
  have h2 := ElGamal.eq_pure_of_apply_eq_one h1
  have h3 : ([true], m) ∈ (AE.dec C.pC C.e k c).support ∧
      ∀ r ∈ (AE.dec C.pC C.e k c).support, r = ([true], m) := by
    have hs : ∀ r ∈ (AE.dec C.pC C.e k c).support, r = ([true], m) := by
      intro r hr
      have : r ∈ ((AE.enc C.pC C.e k m).bind (AE.dec C.pC C.e k)).support :=
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨c, hc, hr⟩
      rw [h2, PMF.support_pure] at this
      exact this
    obtain ⟨r, hr⟩ := (AE.dec C.pC C.e k c).support_nonempty
    exact ⟨hs r hr ▸ hr, hs⟩
  ext r
  by_cases hr : r = ([true], m)
  · subst hr
    rw [PMF.pure_apply, if_pos rfl]
    have := (PMF.apply_eq_one_iff _ _).mpr (Set.eq_singleton_iff_unique_mem.mpr h3)
    exact this
  · rw [PMF.pure_apply, if_neg hr, PMF.apply_eq_zero_iff]
    exact fun h => hr (h3.2 r h)

/-- **Correctness** of `E_CS` (Definition 11.1). -/
theorem correct_of_laws (hv : C.P.Valid) {secK zLen : ℕ}
    (hK : C.pK = ElGamal.kdfParams C.P secK zLen) (hWD : KDF.WellDefined C.pK C.h)
    (hlen : C.pC.keyLen = C.pK.zLen) (hmsg : C.pC.msgLens = C.p.msgLens)
    (hC : AE.Correct C.pC C.e)
    (hct : ∀ k m c, c ∈ (AE.enc C.pC C.e k m).support → c.length ≤ C.ctLen)
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool} (hl : Laws C impl D st)
    (hD : ∀ a ∈ D.support, a < C.P.q) : PKE.Correct C.p impl := by
  have hq : 0 < C.P.q := hv.2.1.pos
  intro pk sk m hks hm
  rw [hl.keyGen, PMF.mem_support_bind_iff] at hks
  obtain ⟨α, hα, hks⟩ := hks
  rw [PMF.support_map, Set.mem_image] at hks
  obtain ⟨R, hR, hpk⟩ := hks
  simp only [Prod.mk.injEq] at hpk
  obtain ⟨rfl, rfl⟩ := hpk
  rw [hl.enc α hα R hR m hm, PMF.bind_bind]
  have key : ∀ β ∈ D.support, (csEnc C α R β m).bind (PKE.dec C.p impl (st α R)) =
      PMF.pure (PKE.encResult (some m)) := by
    intro β hβ
    have hβq := hD β hβ
    have hγq : α * β % C.P.q < C.P.q := Nat.mod_lt _ hq
    unfold csEnc
    rw [PMF.bind_bind]
    refine bind_eq_pure_of_support _ _ _ fun k hk => ?_
    rw [PMF.bind_map]
    refine bind_eq_pure_of_support _ _ _ fun c hc => ?_
    simp only [Function.comp_apply]
    rw [hl.dec α hα R hR]
    unfold csDec
    rw [show (4 : ℕ) = [C.P.elt β, C.P.elt (α * β % C.P.q),
      C.P.elt ((h1E C α R + rhoOf C R.s (C.P.elt β) (C.P.elt (α * β % C.P.q)) * h2E C α R) * β
        % C.P.q), c].length from rfl, CPACipher.decodeArgs_encodeTuple]
    simp only
    rw [if_pos ⟨InG_elt C hβq, InG_elt C hγq⟩]
    unfold decCore
    rw [dlogOf_elt C hv hβq, dlogOf_elt C hv hγq, h12E_mul, if_pos rfl, ← hE_mul]
    obtain ⟨k₀, hk₀⟩ := kdf_pure C (C.P.elt β) (C.P.elt (hE C α R * β % C.P.q))
    rw [hk₀, PMF.support_pure, Set.mem_singleton_iff] at hk
    subst hk
    rw [hk₀, PMF.pure_bind]
    have hklen : k.length = C.pC.keyLen := by
      rw [hlen]
      have hk' : k ∈ (KDF.eval C.pK C.h (C.P.elt β) (C.P.elt (hE C α R * β % C.P.q))).support := by
        rw [hk₀]; simp
      rw [hK] at hWD hk' ⊢
      exact ElGamal.length_of_mem_support_eval hWD (ElGamal.elt_mem_groupSet C.P hβq)
        (ElGamal.elt_mem_groupSet C.P (Nat.mod_lt _ hq)) hk'
    have hmC : Cipher.IsMsg C.pC m := by
      unfold Cipher.IsMsg HasLen; rw [hmsg]; exact hm
    unfold symDec
    rw [if_pos (hct _ _ _ hc), dec_eq_pure_of_correct C hC hklen hmC hc, PMF.pure_map]
    unfold AE.decAnswerIn PKE.encResult
    rw [if_pos ⟨rfl, hmC⟩]
  rw [bind_eq_pure_of_support _ _ _ key, PMF.pure_apply, if_pos rfl]

end CramerShoup

end Foundations
