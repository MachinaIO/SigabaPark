import Definitions.Def_Foundations_Game
import Mathlib

/-!
# The domination free checksum encoding of Winternitz signatures

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 14.3.1 (pp. 592–593):
**Definition 14.4** (domination, domination free functions `P : M → I_d^n`, p. 591) and the
function `P` of Section 14.3.1 with **Lemma 14.5** (p. 593): it is domination free.

## Definition 14.4

For `s, s' ∈ I_d^n` (`I_d = {0, …, d}`), `s'` **dominates** `s` if `s'ᵢ ≥ sᵢ` for all `i`
(`Dominates s s'`: equal lengths and entrywise `≤`). `P` is **domination free** on `{0,1}^v`
(`DominationFree v P`) if for all distinct messages `m, m'` of `v` bits, `P(m')` does not
dominate `P(m)`.

## The function `P` (`encode d n₀ n₁`)

Messages `m ∈ {0,1}^v` are read as integers `bitsVal m = Σ mᵢ 2^i` (little endian; the book only
says "treat `m` as an integer in `[0, 2^v)`"). With base `b = d + 1`:

* `s = (s₁, …, s_{n₀})`: the `n₀` base-`b` digits of `m` (`msgDigits`, digit `i` is
  `⌊m / b^i⌋ mod b`, least significant first);
* `c = d n₀ − Σ sᵢ` (`checksum`, in `[0, d n₀]`);
* `(c₁, …, c_{n₁})`: the `n₁` base-`b` digits of `c`;
* `P(m) = (s₁, …, s_{n₀}, c₁, …, c_{n₁}) ∈ I_d^{n₀ + n₁}`.

**Lemma 14.5** (`dominationFree_encode`): if `2^v ≤ b^{n₀}` (the digits of `m` determine `m`) and
`d n₀ < b^{n₁}` (the digits of `c` determine `c`), `encode d n₀ n₁` is domination free. Proof: if
`P(m')` dominates `P(m)`, the message digits give `Σ s'ᵢ ≥ Σ sᵢ`, so `c' ≤ c`; the checksum
digits give `c' ≥ c` (a number is the weighted sum of its digits, monotone in each digit); so
`Σ s'ᵢ = Σ sᵢ`, hence `s' = s` (entrywise `≥` with equal sums) and `m' = m`.

**The book's parameters** (`bookN0`, `bookN1`): `n₀` is the least integer with
`2^v ≤ (d+1)^{n₀}` (`Nat.clog (d+1) (2^v)`) and `n₁ = ⌈log_{d+1}(d n₀)⌉ + 1`
(`Nat.clog (d+1) (d n₀) + 1`); `bookConditions` checks both conditions for `d ≥ 1`. (The book's
table on p. 592 counts the slightly smaller `n₁` with `d n₀ < (d+1)^{n₁}`, e.g. `67` chains for
`v = 256, d = 15`; the formula gives `68`. Lemma 14.5 holds for every `n₁` with
`d n₀ < (d+1)^{n₁}`.)
-/

namespace Foundations.Winternitz

/-! ### Definition 14.4 -/

/-- `s'` dominates `s`: the same length and `s'ᵢ ≥ sᵢ` for every `i`. -/
def Dominates (s s' : List ℕ) : Prop :=
  s.length = s'.length ∧ ∀ i < s.length, s.getD i 0 ≤ s'.getD i 0

/-- **Definition 14.4**: `P` is domination free on the messages of `v` bits. -/
def DominationFree (v : ℕ) (P : List Bool → List ℕ) : Prop :=
  ∀ m m' : List Bool, m.length = v → m'.length = v → m ≠ m' → ¬ Dominates (P m) (P m')

/-- `P` maps the messages of `v` bits into `I_d^N`. -/
def IntoRange (v d N : ℕ) (P : List Bool → List ℕ) : Prop :=
  ∀ m : List Bool, m.length = v → (P m).length = N ∧ ∀ i < N, (P m).getD i 0 ≤ d

/-! ### Messages as integers, digits -/

/-- A word as an integer, least significant bit first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

theorem bitsVal_lt : ∀ m : List Bool, bitsVal m < 2 ^ m.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have := bitsVal_lt bs
    cases b <;> simp [bitsVal, pow_succ] <;> omega

theorem bitsVal_inj : ∀ {m m' : List Bool}, m.length = m'.length → bitsVal m = bitsVal m' →
    m = m'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: bs, b' :: bs', hl, h => by
    simp only [bitsVal] at h
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h ⊢ <;> omega
    subst hb
    have h' : bitsVal bs = bitsVal bs' := by omega
    rw [bitsVal_inj (by simpa using hl) h']

/-- The base-`b` digit `i` of `x`. -/
def digit (b i x : ℕ) : ℕ := x / b ^ i % b

/-- The first `k` base-`b` digits of `x`, least significant first. -/
def digits (b k x : ℕ) : List ℕ := (List.range k).map fun i => digit b i x

theorem length_digits (b k x : ℕ) : (digits b k x).length = k := by simp [digits]

theorem getD_digits {b k x i : ℕ} (hi : i < k) : (digits b k x).getD i 0 = digit b i x := by
  unfold digits
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem digit_le {d i x : ℕ} : digit (d + 1) i x ≤ d := by
  unfold digit
  have := Nat.mod_lt (x / (d + 1) ^ i) (Nat.succ_pos d)
  exact Nat.lt_succ_iff.mp this

/-- A number modulo `b^k` is the weighted sum of its first `k` digits. -/
theorem mod_pow_eq_sum (b x : ℕ) : ∀ k, x % b ^ k = ∑ i ∈ Finset.range k, digit b i x * b ^ i
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Nat.mod_pow_succ, mod_pow_eq_sum b x k, Finset.sum_range_succ, digit]
    ring

/-- Digitwise `≤` implies `≤` for numbers below `b^k`. -/
theorem le_of_digit_le {b k x y : ℕ} (hx : x < b ^ k) (hy : y < b ^ k)
    (h : ∀ i < k, digit b i x ≤ digit b i y) : x ≤ y := by
  have ex := mod_pow_eq_sum b x k
  have ey := mod_pow_eq_sum b y k
  rw [Nat.mod_eq_of_lt hx] at ex
  rw [Nat.mod_eq_of_lt hy] at ey
  rw [ex, ey]
  exact Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_right _ (h i (Finset.mem_range.1 hi))

/-- Equal digits imply equal numbers below `b^k`. -/
theorem eq_of_digit_eq {b k x y : ℕ} (hx : x < b ^ k) (hy : y < b ^ k)
    (h : ∀ i < k, digit b i x = digit b i y) : x = y :=
  le_antisymm (le_of_digit_le hx hy fun i hi => (h i hi).le)
    (le_of_digit_le hy hx fun i hi => (h i hi).ge)

/-! ### The encoding -/

/-- The digit sum `Σ_{i < n₀} sᵢ` of the message. -/
def digitSum (d n₀ : ℕ) (m : List Bool) : ℕ :=
  ∑ i ∈ Finset.range n₀, digit (d + 1) i (bitsVal m)

/-- The base-`(d+1)` digits `(s₁, …, s_{n₀})` of the message. -/
def msgDigits (d n₀ : ℕ) (m : List Bool) : List ℕ := digits (d + 1) n₀ (bitsVal m)

/-- The checksum `c = d n₀ − Σ sᵢ`. -/
def checksum (d n₀ : ℕ) (m : List Bool) : ℕ := d * n₀ - digitSum d n₀ m

/-- **The function `P` of Section 14.3.1**: the message digits followed by the checksum digits. -/
def encode (d n₀ n₁ : ℕ) (m : List Bool) : List ℕ :=
  msgDigits d n₀ m ++ digits (d + 1) n₁ (checksum d n₀ m)

theorem digitSum_le (d n₀ : ℕ) (m : List Bool) : digitSum d n₀ m ≤ d * n₀ := by
  unfold digitSum
  calc _ ≤ ∑ _i ∈ Finset.range n₀, d := Finset.sum_le_sum fun _ _ => digit_le
    _ = d * n₀ := by simp [mul_comm]

theorem length_encode (d n₀ n₁ : ℕ) (m : List Bool) : (encode d n₀ n₁ m).length = n₀ + n₁ := by
  simp [encode, msgDigits, length_digits]

theorem getD_encode_lt {d n₀ n₁ i : ℕ} (m : List Bool) (hi : i < n₀) :
    (encode d n₀ n₁ m).getD i 0 = digit (d + 1) i (bitsVal m) := by
  unfold encode msgDigits
  rw [List.getD_append _ _ _ _ (by rw [length_digits]; exact hi), getD_digits hi]

theorem getD_encode_ge {d n₀ n₁ i : ℕ} (m : List Bool) (hi : i < n₁) :
    (encode d n₀ n₁ m).getD (n₀ + i) 0 = digit (d + 1) i (checksum d n₀ m) := by
  unfold encode msgDigits
  rw [List.getD_append_right _ _ _ _ (by rw [length_digits]; omega), length_digits,
    Nat.add_sub_cancel_left, getD_digits hi]

/-- `P` maps into `I_d^{n₀ + n₁}`. -/
theorem intoRange_encode (v d n₀ n₁ : ℕ) : IntoRange v d (n₀ + n₁) (encode d n₀ n₁) := by
  intro m _
  refine ⟨length_encode d n₀ n₁ m, fun i hi => ?_⟩
  by_cases h : i < n₀
  · rw [getD_encode_lt m h]; exact digit_le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [getD_encode_ge m (by omega)]; exact digit_le

/-- **Lemma 14.5**: with `2^v ≤ (d+1)^{n₀}` and `d n₀ < (d+1)^{n₁}`, the checksum encoding is
domination free. -/
theorem dominationFree_encode {v d n₀ n₁ : ℕ} (h0 : 2 ^ v ≤ (d + 1) ^ n₀)
    (h1 : d * n₀ < (d + 1) ^ n₁) : DominationFree v (encode d n₀ n₁) := by
  intro m m' hm hm' hne ⟨_, hdom⟩
  rw [length_encode] at hdom
  -- the message digits of `m'` dominate those of `m`
  have hs : ∀ i < n₀, digit (d + 1) i (bitsVal m) ≤ digit (d + 1) i (bitsVal m') := by
    intro i hi
    have := hdom i (by omega)
    rwa [getD_encode_lt m hi, getD_encode_lt m' hi] at this
  -- and so do the checksum digits
  have hc : ∀ i < n₁, digit (d + 1) i (checksum d n₀ m) ≤ digit (d + 1) i (checksum d n₀ m') := by
    intro i hi
    have := hdom (n₀ + i) (by omega)
    rwa [getD_encode_ge m hi, getD_encode_ge m' hi] at this
  have hsum : digitSum d n₀ m ≤ digitSum d n₀ m' :=
    Finset.sum_le_sum fun i hi => hs i (Finset.mem_range.1 hi)
  have hb1 := digitSum_le d n₀ m
  have hb2 := digitSum_le d n₀ m'
  have hcle : checksum d n₀ m ≤ checksum d n₀ m' :=
    le_of_digit_le (lt_of_le_of_lt (Nat.sub_le _ _) h1) (lt_of_le_of_lt (Nat.sub_le _ _) h1) hc
  have hseq : digitSum d n₀ m = digitSum d n₀ m' := by
    unfold checksum at hcle; omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun i hi => hs i (Finset.mem_range.1 hi)).1 hseq
  have hv : bitsVal m = bitsVal m' := by
    refine eq_of_digit_eq (lt_of_lt_of_le (bitsVal_lt m) (hm ▸ h0))
      (lt_of_lt_of_le (bitsVal_lt m') (hm' ▸ h0)) fun i hi => hall i (Finset.mem_range.2 hi)
  exact hne (bitsVal_inj (hm.trans hm'.symm) hv)

/-! ### The book's parameters -/

/-- `n₀`: the least integer with `2^v ≤ (d+1)^{n₀}`. -/
def bookN0 (v d : ℕ) : ℕ := Nat.clog (d + 1) (2 ^ v)

/-- `n₁ = ⌈log_{d+1}(d n₀)⌉ + 1`. -/
def bookN1 (v d : ℕ) : ℕ := Nat.clog (d + 1) (d * bookN0 v d) + 1

/-- The book's parameters satisfy the conditions of Lemma 14.5 (for `d ≥ 1`). -/
theorem bookConditions {v d : ℕ} (hd : 1 ≤ d) :
    2 ^ v ≤ (d + 1) ^ bookN0 v d ∧ d * bookN0 v d < (d + 1) ^ bookN1 v d := by
  have hb : 1 < d + 1 := by omega
  refine ⟨Nat.le_pow_clog hb _, ?_⟩
  have h := Nat.le_pow_clog hb (d * bookN0 v d)
  have hpos : 1 ≤ (d + 1) ^ Nat.clog (d + 1) (d * bookN0 v d) := Nat.one_le_pow _ _ (by omega)
  rw [bookN1, pow_succ]
  nlinarith

/-- **Lemma 14.5 for the book's parameters.** -/
theorem dominationFree_book {v d : ℕ} (hd : 1 ≤ d) :
    DominationFree v (encode d (bookN0 v d) (bookN1 v d)) :=
  dominationFree_encode (bookConditions hd).1 (bookConditions hd).2

/-! ### Sanity checks -/

/-- The all-zero encoding of a two-message space is not domination free. -/
example : ¬ DominationFree 1 (fun _ => [0]) := by
  intro h
  exact h [false] [true] rfl rfl (by simp) ⟨rfl, fun i hi => le_refl _⟩

/-- `v = 256`, `d = 15`: `n₀ = 64` message digits. -/
example : 2 ^ 256 ≤ (15 + 1) ^ 64 := by norm_num

end Foundations.Winternitz
