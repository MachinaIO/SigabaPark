import Definitions.Def_Foundations_RSATDF_Sampler

/-!
# Hard-wired Miller–Rabin bases with a witness that is not a multiple of `n` (corrected node)

A correction of `RSATDF.MRBases` / `RSATDF.MRBasesExist` (`Def_Foundations_RSATDF_Sampler`), which
are kept unchanged.

**The gap.** `MRBases ℓ B` only promises, for every odd composite `n < 2^ℓ`, some `a ∈ B` with
`¬ MRLiar n a`. The bases go up to `2^{2ℓ} > n`, so such an `a` may be a multiple of `n`, and a
multiple of `n` is never a strong liar for any `n > 1` (`a^d ≡ 0`, and `0 ∉ {1, n − 1}`), prime or
not (`not_mrLiar_of_dvd`). A test "`m` is prime iff every base is a liar" therefore rejects every
prime dividing a base, and a test that skips the bases with `a ≡ 0 (mod m)` (the only sound
choice, by `RSATDF.mrLiar_of_prime`) may skip exactly the witness `MRBases` provides. So
`MRBasesExist → PrimalityProg` cannot be proved through the bases it supplies.

**The fix.** `MRBasesNZ ℓ B` asks for a witness `a ∈ B` with `a % n ≠ 0`; the counting argument
still works (bases below `2^{2ℓ}` that are liars or multiples of a fixed odd composite `n` are at
most a `3/4` fraction, and `2^ℓ (3/4)^{3ℓ} < 1`: `Foundations.RSATDF.mr_bases_nz_of_liars_half`).
With it, the Miller–Rabin test that skips the bases `≡ 0 (mod m)` and accepts iff every other base
is a strong liar is exact (`Foundations.RSATDF.primality_prog_of_bases_nz`).
-/

namespace Foundations

namespace RSATDF

/-- A multiple of `n > 1` is never a strong liar for `n`. -/
theorem not_mrLiar_of_dvd {n a : ℕ} (hn : 1 < n) (ha : n ∣ a) :
    ¬ MRLiar n a := by
  have hd : 0 < mrD n := by
    have := two_pow_mrS_mul_mrD n
    rcases Nat.eq_zero_or_pos (mrD n) with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  have hz : ∀ k, 0 < k → a ^ k % n = 0 := fun k hk =>
    Nat.mod_eq_zero_of_dvd (dvd_trans ha (dvd_pow_self a hk.ne'))
  unfold MRLiar
  rintro (h | ⟨i, -, h⟩)
  · rw [hz _ hd] at h; exact absurd h (by norm_num)
  · rw [hz _ (Nat.mul_pos (Nat.two_pow_pos _) hd)] at h; omega

/-- `B` contains, for every odd composite `n < 2^ℓ`, a Miller–Rabin witness `a` that is **not a
multiple of `n`**. -/
def MRBasesNZ (ℓ : ℕ) (B : Finset ℕ) : Prop :=
  ∀ n : ℕ, n < 2 ^ ℓ → 1 < n → n % 2 = 1 → ¬ n.Prime → ∃ a ∈ B, a % n ≠ 0 ∧ ¬ MRLiar n a

/-- For every `ℓ`, a set of at most `3ℓ` bases below `2^{2ℓ}` with a witness not divisible by `n`
for every odd composite `n < 2^ℓ`. -/
def MRBasesNZExist : Prop :=
  ∀ ℓ : ℕ, ∃ B : Finset ℕ, B.card ≤ 3 * ℓ ∧ (∀ a ∈ B, a < 2 ^ (2 * ℓ)) ∧ MRBasesNZ ℓ B

/-- `MRBasesNZ` is stronger than `MRBases`. -/
theorem mrBases_of_nz {ℓ : ℕ} {B : Finset ℕ} (h : MRBasesNZ ℓ B) : MRBases ℓ B := by
  intro n h1 h2 h3 h4
  obtain ⟨a, ha, -, hl⟩ := h n h1 h2 h3 h4
  exact ⟨a, ha, hl⟩

end RSATDF

end Foundations
