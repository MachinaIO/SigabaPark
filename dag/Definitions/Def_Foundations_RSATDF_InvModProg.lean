import Definitions.Def_Foundations_RSATDF_MRProg
import Definitions.Def_Foundations_RSATDF_InvMod

/-!
# Extended Euclid as a tape program: `InvModProg`

An explicit coin-free program `invProg W : Prog 47` (on the register file of
`Def_Foundations_RSATDF_MRProg`: registers on tapes `0 … 23`, scratch `24 … 46`) that, from `a` and
`N` (`1 < N`, both `W`-bit) on the registers `A` and `N`, leaves `[decide (Coprime a N)]` on the
register `FLAG` and, when coprime, a `W`-bit inverse of `a` modulo `N` on the register `OUT`
(`run_invProg`), with polynomial bounds (`bounds_invProg`). Hence `invModProg : InvModProg`.

## The algorithm (`K = 2W + 2` bits per register)

Euclid's algorithm on `(r₀, r₁) = (N, a mod N)` with the coefficients `s₀, s₁` kept modulo `N`
(`r_i ≡ s_i · a (mod N)`), one step (`eStep`) per round of a loop of `K` rounds:

* if `r₁ = 0` nothing happens;
* otherwise the quotient is never formed: a restoring long division (`dStep`, `W + 1` rounds from
  `D = r₁ · 2^W`, `D` halved each round) yields `r₀ mod r₁` and, by Horner's rule modulo `N`,
  `t = ⌊r₀ / r₁⌋ · s₁ mod N` (doubling `t` and adding `s₁` on each quotient bit `1`, with `addModP`);
  then `(r₀, r₁, s₀, s₁) := (r₁, r₀ mod r₁, s₁, (s₀ + t (N − 1)) mod N)` (`mulModP`, `addModP`).

Termination: two steps at least halve `r₀` (`eStep_two`), and `r₀ ≤ N < 2^W`, so `2W` steps reach
`r₁ = 0` (`eStep_iter_final`); then `r₀ = gcd(a, N)` and `s₀ a ≡ r₀`. Division uses only
subtraction (`subP`), comparison (`ltP`), doubling (`shlP`) and halving (`sin false`). The flag is
`[r₀ = 1]` (`eqInto`) and the output the `W` low bits of `s₀` (a `push` loop).

Every block is proved in the form `run block (G r) = G (step r)` of `MRProg`; the main part is in
the `NoGrow` fragment, so `timeBound ≤ tbC (L + 1)^tbD` with a loop-free prefix of `O(W)`
primitives (`bounds_invProg`).
-/

namespace Foundations.RSATDF.InvModP

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Foundations.ModArith
open Foundations.RSATDF.MRProg

/-! ### Euclid's algorithm with coefficients modulo `N`, on numbers -/

/-- One step on `(r₀, r₁, s₀, s₁)`. -/
def eStep (N : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if st.2.1 = 0 then st else
    (st.2.1, st.1 % st.2.1, st.2.2.2,
      (st.2.2.1 + st.1 / st.2.1 * st.2.2.2 % N * (N - 1) % N) % N)

/-- The invariant of Euclid's algorithm for `a` modulo `N`. -/
structure EInv (N a : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : Prop where
  c0 : ((st.1 : ℕ) : ZMod N) = (st.2.2.1 : ZMod N) * a
  c1 : ((st.2.1 : ℕ) : ZMod N) = (st.2.2.2 : ZMod N) * a
  g : Nat.gcd st.1 st.2.1 = Nat.gcd a N
  s0 : st.2.2.1 < N
  s1 : st.2.2.2 < N
  lt : st.2.1 < st.1
  le : st.1 ≤ N

theorem eStep_fix {N : ℕ} {st : ℕ × ℕ × ℕ × ℕ} (h : st.2.1 = 0) : eStep N st = st := by
  simp [eStep, h]

theorem natCast_sub_one {N : ℕ} (hN : 1 ≤ N) : ((N - 1 : ℕ) : ZMod N) = -1 := by
  have : ((N - 1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hN, ZMod.natCast_self]
  rw [Nat.cast_one] at this
  linear_combination this

theorem eInv_step {N a : ℕ} {st : ℕ × ℕ × ℕ × ℕ} (h : EInv N a st) : EInv N a (eStep N st) := by
  obtain ⟨r0, r1, s0, s1⟩ := st
  by_cases h1 : r1 = 0
  · rw [eStep_fix (by exact h1)]; exact h
  have hr1 : 0 < r1 := Nat.pos_of_ne_zero h1
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) h.s1
  simp only [eStep, h1, ite_false]
  refine ⟨h.c1, ?_, ?_, h.s1, Nat.mod_lt _ hN, Nat.mod_lt _ hr1, ?_⟩
  · simp only
    have hd := Nat.mod_add_div r0 r1
    have e1 : ((r0 % r1 : ℕ) : ZMod N) = (r0 : ZMod N) - (r1 : ZMod N) * ((r0 / r1 : ℕ) : ZMod N) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, hd]
    rw [e1, h.c0, h.c1]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_sub_one hN]
    ring
  · simp only
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact h.g
  · exact (le_of_lt h.lt).trans h.le

theorem eInv_init {N a : ℕ} (hN : 1 < N) : EInv N a (N, a % N, 0, 1) where
  c0 := by simp
  c1 := by simp
  g := by
    simp only
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  s0 := show 0 < N by omega
  s1 := hN
  lt := Nat.mod_lt _ (by omega)
  le := le_rfl

/-- **Two steps halve `r₀`** (or reach `r₁ = 0`). -/
theorem eStep_two {N a : ℕ} {st : ℕ × ℕ × ℕ × ℕ} (h : EInv N a st) :
    (eStep N (eStep N st)).2.1 = 0 ∨ 2 * (eStep N (eStep N st)).1 ≤ st.1 := by
  obtain ⟨r0, r1, s0, s1⟩ := st
  have hlt : r1 < r0 := h.lt
  by_cases h1 : r1 = 0
  · left
    have e : eStep N (r0, r1, s0, s1) = (r0, r1, s0, s1) := eStep_fix h1
    rw [e, e]; exact h1
  by_cases h2 : r0 % r1 = 0
  · left
    have e : (eStep N (r0, r1, s0, s1)).2.1 = 0 := by simp [eStep, h1, h2]
    rw [eStep_fix e]; exact e
  right
  simp only [eStep, h1, h2, ite_false]
  have hm : r0 % r1 < r1 := Nat.mod_lt _ (Nat.pos_of_ne_zero h1)
  have hm2 : r0 % r1 ≤ r0 - r1 := by
    rw [Nat.mod_eq_sub_mod hlt.le]; exact Nat.mod_le _ _
  omega

theorem eInv_iter {N a : ℕ} : ∀ (n : ℕ) {st : ℕ × ℕ × ℕ × ℕ}, EInv N a st →
    EInv N a ((eStep N)^[n] st)
  | 0, _, h => h
  | n + 1, _, h => by
    rw [Function.iterate_succ_apply]; exact eInv_iter n (eInv_step h)

theorem eStep_iter_fix {N : ℕ} {st : ℕ × ℕ × ℕ × ℕ} (h : st.2.1 = 0) :
    ∀ n, (eStep N)^[n] st = st :=
  fun n => Function.iterate_fixed (eStep_fix h) n

theorem eStep_iter_two {N a : ℕ} : ∀ (t : ℕ) {st : ℕ × ℕ × ℕ × ℕ}, EInv N a st →
    ((eStep N)^[2 * t] st).2.1 = 0 ∨ 2 ^ t * ((eStep N)^[2 * t] st).1 ≤ st.1
  | 0, st, _ => Or.inr (by simp)
  | t + 1, st, h => by
    have e : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [e, Function.iterate_add_apply]
    have h2 := eStep_two h
    set st2 := (eStep N)^[2] st with hst2
    have hst2' : st2 = eStep N (eStep N st) := rfl
    rcases h2 with h2 | h2
    · left
      rw [← hst2'] at h2
      rw [eStep_iter_fix h2]; exact h2
    · rw [← hst2'] at h2
      rcases eStep_iter_two t (eInv_iter 2 h) with h3 | h3
      · exact Or.inl h3
      · right
        rw [pow_succ]
        calc 2 ^ t * 2 * ((eStep N)^[2 * t] st2).1 = 2 * (2 ^ t * ((eStep N)^[2 * t] st2).1) := by
              ring
          _ ≤ 2 * st2.1 := Nat.mul_le_mul_left _ h3
          _ ≤ st.1 := h2

/-- **Euclid terminates within `2W + 2` steps** from `(N, a mod N, 0, 1)` when `N < 2^W`. -/
theorem eStep_final {N a W : ℕ} (hN : 1 < N) (hW : N < 2 ^ W) :
    ((eStep N)^[2 * W + 2] (N, a % N, 0, 1)).2.1 = 0 := by
  have hI := eInv_init (a := a) hN
  have e : 2 * W + 2 = 2 + 2 * W := by ring
  rw [e, Function.iterate_add_apply]
  rcases eStep_iter_two W hI with h | h
  · rw [eStep_iter_fix h]; exact h
  · exfalso
    have hI' := eInv_iter (2 * W) hI
    have h1 := hI'.lt
    simp only at h
    have : ((eStep N)^[2 * W] (N, a % N, 0, 1)).1 = 0 := by
      by_contra hne
      have : 2 ^ W ≤ 2 ^ W * ((eStep N)^[2 * W] (N, a % N, 0, 1)).1 :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    omega

/-- **The result of Euclid's algorithm**: `r₁ = 0`, `r₀ = gcd(a, N)`, `s₀ a ≡ r₀ (mod N)`, `s₀ < N`. -/
theorem eStep_result {N a W : ℕ} (hN : 1 < N) (hW : N < 2 ^ W) :
    let st := (eStep N)^[2 * W + 2] (N, a % N, 0, 1)
    st.1 = Nat.gcd a N ∧ ((st.1 : ℕ) : ZMod N) = (st.2.2.1 : ZMod N) * a ∧ st.2.2.1 < N := by
  intro st
  have hI := eInv_iter (2 * W + 2) (eInv_init (a := a) hN)
  have h0 := eStep_final (a := a) hN hW
  refine ⟨?_, hI.c0, hI.s0⟩
  have := hI.g
  rw [h0, Nat.gcd_zero_right] at this
  exact this

/-! ### Restoring division with Horner's rule modulo `N`, on numbers -/

/-- One round on `(rem, D, t)`: `t := 2t mod N`; if `D ≤ rem`, `rem := rem − D` and
`t := t + s₁ mod N`; `D := D / 2`. -/
def dStep (N s1 : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if x.1 < x.2.1 then (x.1, x.2.1 / 2, (x.2.2 + x.2.2) % N)
  else (x.1 - x.2.1, x.2.1 / 2, ((x.2.2 + x.2.2) % N + s1) % N)

/-- The state before the round processing bit `m` of the quotient `q = R0 / R1`. -/
def lev (N s1 R0 R1 m : ℕ) : ℕ × ℕ × ℕ :=
  (R1 * (R0 / R1 % 2 ^ (m + 1)) + R0 % R1, R1 * 2 ^ m, R0 / R1 / 2 ^ (m + 1) * s1 % N)

theorem dStep_lev (N s1 R0 R1 m : ℕ) (hR1 : 0 < R1) :
    dStep N s1 (lev N s1 R0 R1 m) =
      (R1 * (R0 / R1 % 2 ^ m) + R0 % R1, R1 * 2 ^ m / 2, R0 / R1 / 2 ^ m * s1 % N) := by
  set q := R0 / R1 with hq
  set r := R0 % R1 with hr
  have hrl : r < R1 := Nat.mod_lt _ hR1
  set b := q / 2 ^ m % 2 with hb
  have hb2 : b < 2 := Nat.mod_lt _ (by norm_num)
  have hmod : q % 2 ^ (m + 1) = q % 2 ^ m + 2 ^ m * b := by
    rw [hb, Nat.mod_pow_succ]
  have hdiv : q / 2 ^ m = 2 * (q / 2 ^ (m + 1)) + b := by
    rw [hb, pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (q / 2 ^ m) 2
    omega
  have hsmall : R1 * (q % 2 ^ m) + r < R1 * 2 ^ m := by
    have h1 : q % 2 ^ m + 1 ≤ 2 ^ m := Nat.mod_lt _ (by positivity)
    have h2 : R1 * (q % 2 ^ m + 1) ≤ R1 * 2 ^ m := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  unfold lev dStep
  simp only
  rw [hmod]
  have hrem : R1 * (q % 2 ^ m + 2 ^ m * b) + r = R1 * (q % 2 ^ m) + r + R1 * 2 ^ m * b := by ring
  rw [hrem]
  have ht : ∀ t : ℕ, (t * s1 % N + t * s1 % N) % N = 2 * t * s1 % N := fun t => by
    rw [← Nat.add_mod, two_mul, add_mul]
  rcases (by omega : b = 0 ∨ b = 1) with h0 | h1
  · have : R1 * (q % 2 ^ m) + r + R1 * 2 ^ m * b < R1 * 2 ^ m := by rw [h0]; simpa using hsmall
    rw [if_pos this, ht, hdiv, h0]
    simp only [Nat.mul_zero, Nat.add_zero]
    rfl
  · have : ¬ (R1 * (q % 2 ^ m) + r + R1 * 2 ^ m * b < R1 * 2 ^ m) := by rw [h1]; omega
    rw [if_neg this, ht, hdiv, h1]
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    show (2 * (q / 2 ^ (m + 1)) * s1 % N + s1) % N = (2 * (q / 2 ^ (m + 1)) + 1) * s1 % N
    rw [Nat.mod_add_mod]
    congr 1
    ring

theorem dStep_lev_succ (N s1 R0 R1 m : ℕ) (hR1 : 0 < R1) :
    dStep N s1 (lev N s1 R0 R1 (m + 1)) = lev N s1 R0 R1 m := by
  rw [dStep_lev _ _ _ _ _ hR1, lev, pow_succ]
  congr 2
  rw [← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]

theorem dStep_iter_lev (N s1 R0 R1 : ℕ) (hR1 : 0 < R1) :
    ∀ j m, (dStep N s1)^[j] (lev N s1 R0 R1 (m + j)) = lev N s1 R0 R1 m
  | 0, m => rfl
  | j + 1, m => by
    rw [Function.iterate_succ_apply, show m + (j + 1) = (m + j) + 1 by ring,
      dStep_lev_succ _ _ _ _ _ hR1, dStep_iter_lev N s1 R0 R1 hR1 j m]

/-- **The division loop**: `W + 1` rounds from `(R0, R1 · 2^W, 0)` give
`(R0 mod R1, R1 / 2, ⌊R0 / R1⌋ · s₁ mod N)`, when `0 < R1` and `R0 < 2^W`. -/
theorem dStep_result (N s1 R0 R1 W : ℕ) (hR1 : 0 < R1) (hR0 : R0 < 2 ^ W) :
    (dStep N s1)^[W + 1] (R0, R1 * 2 ^ W, 0) = (R0 % R1, R1 / 2, R0 / R1 * s1 % N) := by
  have hq : R0 / R1 < 2 ^ (W + 1) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (hR0.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hstart : lev N s1 R0 R1 (0 + W) = (R0, R1 * 2 ^ W, 0) := by
    rw [lev, zero_add, Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq, Nat.div_add_mod]
    simp
  rw [← hstart, Function.iterate_succ_apply', dStep_iter_lev _ _ _ _ hR1, dStep_lev _ _ _ _ _ hR1]
  simp [Nat.mod_one]

/-! ### Registers (all `K = 2W + 2` bits wide unless said otherwise) -/

/-- The output, `W` bits. -/
def iOUT : Fin NR := 0
/-- `N`. -/
def iN : Fin NR := 1
/-- `1`. -/
def iONE : Fin NR := 2
/-- `0`. -/
def iZERO : Fin NR := 3
/-- `N − 1`. -/
def iNM1 : Fin NR := 6
/-- `r₀`. -/
def iR0 : Fin NR := 7
/-- `r₁`. -/
def iR1 : Fin NR := 8
/-- `s₀`. -/
def iS0 : Fin NR := 9
/-- `s₁`. -/
def iS1 : Fin NR := 10
/-- The remainder of the division. -/
def iREM : Fin NR := 11
/-- The shifted divisor. -/
def iD : Fin NR := 12
/-- The Horner accumulator `t`. -/
def iTT : Fin NR := 13
/-- A temporary for modular results. -/
def iU : Fin NR := 14
/-- The counter of the Euclid loop. -/
def iCO : Fin NR := 15
/-- The counter of the inner loops. -/
def iCI : Fin NR := 16
/-- A template of `W` bits. -/
def iCW : Fin NR := 17
/-- A template of `W + 1` bits. -/
def iCW1 : Fin NR := 18
/-- A comparison flag. -/
def iE : Fin NR := 19
/-- The coprimality flag. -/
def iFLAG : Fin NR := 20
/-- The input `a`. -/
def iA : Fin NR := 22
/-- A temporary. -/
def iX : Fin NR := 23

/-! ### Placements and placed arithmetic -/

/-- `o := subW x y`. -/
def uSb (o x y : Fin NR) : Fin 11 → Fin NT := ![reg o, 24, reg x, reg y, 25, 26, 27, 28, 29, 30, 31]
/-- `o := shl x`. -/
def uSh (o x : Fin NR) : Fin 11 → Fin NT := ![reg o, 24, reg x, 32, 25, 26, 27, 28, 29, 30, 31]
/-- `o := (a + b) mod m`. -/
def uAd (o a b m : Fin NR) : Fin 13 → Fin NT :=
  ![reg o, reg a, reg b, reg m, 24, 25, 26, 27, 28, 29, 30, 31, 32]
/-- `o := (x · y) mod m`. -/
def uMl (o x y m : Fin NR) : Fin 20 → Fin NT :=
  ![reg o, reg x, reg y, reg m, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem run_shR (u : Fin 11 → Fin NT) (hu : Function.Injective u) {o x : Fin NR}
    (h0 : u 0 = reg o) (h2 : u 2 = reg x)
    (hs : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (u i).val) (r : Regs) :
    run (map u shlP) (G r) = G (Function.update r o (shl (r x))) := by
  have hc : Clean11 (G r ∘ u) :=
    ⟨G_hi _ _ (hs 1 (Or.inl rfl)), fun i hi => G_hi _ _ (hs i (Or.inr hi))⟩
  rw [run_map_eq_update hu _ (G r) 0 _ (run_shlP _ hc)]
  simp only [Function.comp_apply, h0, h2, G_reg, update_G]

theorem run_adR (u : Fin 13 → Fin NT) (hu : Function.Injective u) {o a b m : Fin NR}
    (h0 : u 0 = reg o) (h1 : u 1 = reg a) (h2 : u 2 = reg b) (h3 : u 3 = reg m)
    (hs : ∀ i : Fin 13, 4 ≤ i.val → NR ≤ (u i).val) (r : Regs)
    (ha : (r a).length = (r m).length) (hb : (r b).length = (r m).length) (hm0 : r m ≠ [])
    (hav : val (r a) < val (r m)) (hbv : val (r b) < val (r m))
    (hmv : 2 * val (r m) ≤ 2 ^ (r m).length) :
    run (map u addModP) (G r) = G (Function.update r o (addModW (r m) (r a) (r b))) := by
  rw [run_map_addModP hu (G r) (fun i hi => G_hi _ _ (hs i hi))
    (by rw [h1, h3, G_reg, G_reg]; exact ha) (by rw [h2, h3, G_reg, G_reg]; exact hb)
    (by rw [h3, G_reg]; exact hm0) (by rw [h1, h3, G_reg, G_reg]; exact hav)
    (by rw [h2, h3, G_reg, G_reg]; exact hbv) (by rw [h3, G_reg]; exact hmv)]
  rw [h0, h1, h2, h3, G_reg, G_reg, G_reg, update_G]

theorem uSb_hi (o x y : Fin NR) : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (uSb o x y i).val := by
  intro i hi; fin_cases i <;> simp_all [uSb] <;> decide
theorem uSh_hi (o x : Fin NR) : ∀ i : Fin 11, (i = 1 ∨ 4 ≤ i.val) → NR ≤ (uSh o x i).val := by
  intro i hi; fin_cases i <;> simp_all [uSh] <;> decide
theorem uAd_hi (o a b m : Fin NR) : ∀ i : Fin 13, 4 ≤ i.val → NR ≤ (uAd o a b m i).val := by
  intro i hi; fin_cases i <;> simp_all [uAd] <;> decide
theorem uMl_hi (o x y m : Fin NR) : ∀ i : Fin 20, 4 ≤ i.val → NR ≤ (uMl o x y m i).val := by
  intro i hi; fin_cases i <;> simp_all [uMl] <;> decide

theorem run_sinR (b : Bool) (j : Fin NR) (r : Regs) :
    run (sin b (reg j)) (G r) = G (Function.update r j ((r j ++ [b]).tail)) := by
  rw [run_sin, G_reg, update_G]

theorem run_pushR' (a f : Fin NR) (r : Regs) :
    run (Tape.Prog.push (reg a) (reg f)) (G r) =
      G (Function.update r a ((r a ++ [hd (r f)]).tail)) := by
  rw [run_push, G_reg, G_reg, update_G]

/-! ### Words -/

theorem word_eq {w : List Bool} {K v : ℕ} (hl : w.length = K) (hv : val w = v) : w = toBits K v := by
  rw [← hl, ← hv, toBits_val]

theorem val_sinF : ∀ w : List Bool, val ((w ++ [false]).tail) = val w / 2
  | [] => rfl
  | b :: w => by
    simp only [List.cons_append, List.tail_cons, val_append_false, val_cons]
    cases b <;> simp <;> omega

theorem length_sinF {w : List Bool} (h : w ≠ []) : ((w ++ [false]).tail).length = w.length := by
  cases w with
  | nil => exact absurd rfl h
  | cons b w => simp

theorem val_shl (w : List Bool) : val (shl w) = 2 * val w % 2 ^ w.length := by
  simp only [shl, val_take, val_cons, Bool.toNat_false, zero_add]

theorem heads_eq_take {j : ℕ} {b : List Bool} (h : j ≤ b.length) : heads j b = b.take j := by
  have e : b = b.take j ++ b.drop j := (List.take_append_drop j b).symm
  have hl : (b.take j).length = j := by simp [h]
  have := heads_append (b.take j) (b.drop j)
  rw [hl, ← e] at this
  exact this

theorem toBits_lt {K v : ℕ} (h : v < 2 ^ K) : val (toBits K v) = v := toBits_lt_val h

/-! ### The doubling loop: `D := shl D` -/

/-- One round: `X := shl D`, `D := X`, `X := []`. -/
def dblBody : Prog NT := map (uSh iX iD) shlP ⨾ cp (reg iD) (reg iX) ⨾ clr (reg iX)

def dblStep (r : Regs) : Regs := Function.update r iD (shl (r iD))

theorem uSh_XD_inj : Function.Injective (uSh iX iD) := by decide

theorem run_dblBody (r : Regs) (hX : r iX = []) : run dblBody (G r) = G (dblStep r) := by
  simp only [dblBody, run_seq]
  rw [run_shR _ uSh_XD_inj rfl rfl (uSh_hi _ _), run_cpR, run_clrR]
  congr 1
  funext j
  simp only [dblStep, Function.update_apply]
  by_cases h1 : j = iX
  · subst h1; simp (config := {decide := true}) [hX]
  · by_cases h2 : j = iD
    · subst h2; simp (config := {decide := true})
    · simp [h1, h2]

theorem dblStep_cnt (r : Regs) (w : List Bool) :
    dblStep (Function.update r iCI w) = Function.update (dblStep r) iCI w := by
  have h : iD ≠ iCI := by decide
  simp only [dblStep, Function.update_of_ne h]
  exact (Function.update_comm h _ _ _).symm

theorem dblStep_iter (K : ℕ) : ∀ (j : ℕ) (r : Regs) (v : ℕ), r iD = toBits K v → v * 2 ^ j < 2 ^ K →
    dblStep^[j] r = Function.update r iD (toBits K (v * 2 ^ j))
  | 0, r, v, h, _ => by simp [← h]
  | j + 1, r, v, h, hv => by
    rw [Function.iterate_succ_apply']
    rw [dblStep_iter K j r v h (lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (by omega))) hv)]
    simp only [dblStep, Function.update_self, Function.update_idem]
    congr 1
    refine (word_eq (by simp) ?_).trans rfl
    rw [val_shl, length_toBits, toBits_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (by omega))) hv), pow_succ]
    rw [Nat.mod_eq_of_lt (by rw [pow_succ] at hv; linarith)]
    ring

/-! ### The division loop -/

/-- One round of the restoring division: `TT := 2 TT mod N`; `E := [REM < D]`; unless `E`,
`REM := REM − D` and `TT := TT + S1 mod N`; `D := D / 2`. -/
def divBody : Prog NT :=
  cp (reg iX) (reg iTT) ⨾ map (uAd iU iTT iX iN) addModP ⨾ cp (reg iTT) (reg iU) ⨾ clr (reg iU) ⨾
    clr (reg iX) ⨾
    map (uLt iE iREM iD) ltP ⨾
    ifBit (reg iE) (nop (reg iE))
      (map (uSb iX iREM iD) subP ⨾ cp (reg iREM) (reg iX) ⨾ clr (reg iX) ⨾
        map (uAd iU iTT iS1 iN) addModP ⨾ cp (reg iTT) (reg iU) ⨾ clr (reg iU)) ⨾
    clr (reg iE) ⨾ sin false (reg iD)

/-- Write the division state `(rem, D, t)` in the width of `N`. -/
def setD (r : Regs) (x : ℕ × ℕ × ℕ) : Regs :=
  Function.update (Function.update (Function.update r iREM (toBits (r iN).length x.1)) iD
    (toBits (r iN).length x.2.1)) iTT (toBits (r iN).length x.2.2)

/-- The values of the division state. -/
def valsD (r : Regs) : ℕ × ℕ × ℕ := (val (r iREM), val (r iD), val (r iTT))

def divStepR (r : Regs) : Regs := setD r (dStep (val (r iN)) (val (r iS1)) (valsD r))

/-- The invariant of the division loop. -/
structure DivI (r : Regs) : Prop where
  x : r iX = []
  u : r iU = []
  e : r iE = []
  lrem : (r iREM).length = (r iN).length
  ld : (r iD).length = (r iN).length
  ltt : (r iTT).length = (r iN).length
  ls1 : (r iS1).length = (r iN).length
  n0 : r iN ≠ []
  nv : 2 * val (r iN) ≤ 2 ^ (r iN).length
  ttv : val (r iTT) < val (r iN)
  s1v : val (r iS1) < val (r iN)

theorem uAd_dbl_inj : Function.Injective (uAd iU iTT iX iN) := by decide
theorem uAd_s1_inj : Function.Injective (uAd iU iTT iS1 iN) := by decide
theorem uLt_ERD_inj : Function.Injective (uLt iE iREM iD) := by decide
theorem uSb_XRD_inj : Function.Injective (uSb iX iREM iD) := by decide

theorem run_divBody (r : Regs) (h : DivI r) : run divBody (G r) = G (divStepR r) := by
  have hN := h.n0
  have hNpos : val (r iN) ≠ 0 := by have := h.ttv; omega
  simp only [divBody, run_seq]
  rw [run_cpR, run_adR _ uAd_dbl_inj rfl rfl rfl rfl (uAd_hi _ _ _ _) _
    (by simp (config := {decide := true}) [Function.update_apply, h.ltt])
    (by simp (config := {decide := true}) [Function.update_apply, h.ltt])
    (by simp (config := {decide := true}) [Function.update_apply, hN])
    (by simp (config := {decide := true}) [Function.update_apply, h.ttv])
    (by simp (config := {decide := true}) [Function.update_apply, h.ttv])
    (by simp (config := {decide := true}) [Function.update_apply, h.nv]),
    run_cpR, run_clrR, run_clrR]
  have hR0 : r iREM ≠ [] := fun h0 => hN (List.eq_nil_of_length_eq_zero (by rw [← h.lrem, h0]; rfl))
  have hD0 : r iD ≠ [] := fun h0 => hN (List.eq_nil_of_length_eq_zero (by rw [← h.ld, h0]; rfl))
  rw [run_ltR _ uLt_ERD_inj rfl rfl rfl (uLt_hi _ _ _) _
    (by simp (config := {decide := true}) [Function.update_apply, h.lrem, h.ld])
    (by simp (config := {decide := true}) [Function.update_apply, hR0]), run_ifBitR]
  simp (config := {decide := true}) only [Function.update_self, hd_cons, Function.update_of_ne,
    ne_eq, not_false_eq_true, decide_eq_true_eq]
  set A1 := addModW (r iN) (r iTT) (r iTT) with hA1
  have hA1v : val A1 = (val (r iTT) + val (r iTT)) % val (r iN) := val_addModW _ _ hNpos
  have hA1l : A1.length = (r iN).length := length_addModW _ _ _
  have eD : ((r iD ++ [false]).tail) = toBits (r iN).length (val (r iD) / 2) :=
    word_eq (by rw [length_sinF hD0, h.ld]) (val_sinF _)
  by_cases hlt : val (r iREM) < val (r iD)
  · rw [if_pos hlt, run_nopR, run_clrR, run_sinR]
    have hds : dStep (val (r iN)) (val (r iS1)) (valsD r) =
        (val (r iREM), val (r iD) / 2, (val (r iTT) + val (r iTT)) % val (r iN)) := by
      unfold dStep valsD; dsimp only; rw [if_pos hlt]
    congr 1
    funext j
    simp only [divStepR, setD, hds]
    by_cases j1 : j = iD
    · subst j1; simp (config := {decide := true}) [Function.update_apply, eD]
    by_cases j2 : j = iTT
    · subst j2; simp (config := {decide := true}) [Function.update_apply, hA1, addModW]
    by_cases j3 : j = iREM
    · subst j3; simp (config := {decide := true}) [Function.update_apply]
      exact word_eq h.lrem rfl
    by_cases j4 : j = iE
    · subst j4; simp (config := {decide := true}) [Function.update_apply, h.e]
    by_cases j5 : j = iX
    · subst j5; simp (config := {decide := true}) [Function.update_apply, h.x]
    by_cases j6 : j = iU
    · subst j6; simp (config := {decide := true}) [Function.update_apply, h.u]
    simp [Function.update_apply, j1, j2, j3, j4, j5, j6]
  · rw [if_neg hlt]
    simp only [run_seq]
    rw [run_subR _ uSb_XRD_inj rfl rfl rfl (uSb_hi _ _ _) _
      (by simp (config := {decide := true}) [Function.update_apply, h.lrem, h.ld]),
      run_cpR, run_clrR, run_adR _ uAd_s1_inj rfl rfl rfl rfl (uAd_hi _ _ _ _) _
      (by simp (config := {decide := true}) [Function.update_apply, hA1l])
      (by simp (config := {decide := true}) [Function.update_apply, h.ls1])
      (by simp (config := {decide := true}) [Function.update_apply, hN])
      (by simp (config := {decide := true}) [Function.update_apply, hA1v]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hNpos))
      (by simp (config := {decide := true}) [Function.update_apply, h.s1v])
      (by simp (config := {decide := true}) [Function.update_apply, h.nv]),
      run_cpR, run_clrR, run_clrR, run_sinR]
    have eR : subW (r iREM) (r iD) = toBits (r iN).length (val (r iREM) - val (r iD)) :=
      word_eq (by rw [length_subW, h.lrem]) (val_subW_of_le (by rw [h.lrem, h.ld]) (by omega))
    have eT : addModW (r iN) A1 (r iS1) =
        toBits (r iN).length (((val (r iTT) + val (r iTT)) % val (r iN) + val (r iS1)) % val (r iN)) := by
      rw [addModW, hA1v]
    have hds : dStep (val (r iN)) (val (r iS1)) (valsD r) =
        (val (r iREM) - val (r iD), val (r iD) / 2,
          ((val (r iTT) + val (r iTT)) % val (r iN) + val (r iS1)) % val (r iN)) := by
      unfold dStep valsD; dsimp only; rw [if_neg hlt]
    congr 1
    funext j
    simp only [divStepR, setD, hds]
    by_cases j1 : j = iD
    · subst j1; simp (config := {decide := true}) [Function.update_apply, eD]
    by_cases j2 : j = iTT
    · subst j2; simp (config := {decide := true}) [Function.update_apply, eT]
    by_cases j3 : j = iREM
    · subst j3; simp (config := {decide := true}) [Function.update_apply, eR]
    by_cases j4 : j = iE
    · subst j4; simp (config := {decide := true}) [Function.update_apply, h.e]
    by_cases j5 : j = iX
    · subst j5; simp (config := {decide := true}) [Function.update_apply, h.x]
    by_cases j6 : j = iU
    · subst j6; simp (config := {decide := true}) [Function.update_apply, h.u]
    simp [Function.update_apply, j1, j2, j3, j4, j5, j6]

theorem setD_N (r : Regs) (x : ℕ × ℕ × ℕ) : setD r x iN = r iN := by
  simp (config := {decide := true}) [setD, Function.update_apply]

theorem setD_other (r : Regs) (x : ℕ × ℕ × ℕ) {j : Fin NR} (h1 : j ≠ iREM) (h2 : j ≠ iD)
    (h3 : j ≠ iTT) : setD r x j = r j := by
  simp [setD, Function.update_apply, h1, h2, h3]

theorem setD_setD (r : Regs) (x y : ℕ × ℕ × ℕ) : setD (setD r x) y = setD r y := by
  have hN := setD_N r x
  funext j
  simp only [setD, hN]
  by_cases j1 : j = iREM
  · subst j1; simp (config := {decide := true}) [Function.update_apply]
  by_cases j2 : j = iD
  · subst j2; simp (config := {decide := true}) [Function.update_apply]
  by_cases j3 : j = iTT
  · subst j3; simp (config := {decide := true}) [Function.update_apply]
  simp [Function.update_apply, j1, j2, j3]

/-- The division state fits its registers. -/
def BndD (r : Regs) (x : ℕ × ℕ × ℕ) : Prop :=
  x.1 < 2 ^ (r iN).length ∧ x.2.1 < 2 ^ (r iN).length ∧ x.2.2 < val (r iN)

theorem valsD_setD (r : Regs) (x : ℕ × ℕ × ℕ) (hx : BndD r x) : valsD (setD r x) = x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h3' : x.2.2 < 2 ^ (r iN).length := lt_trans h3 (val_lt _)
  simp (config := {decide := true}) only [valsD, setD, Function.update_apply, if_true,
    toBits_lt h3']
  simp (config := {decide := true})
  rw [toBits_lt h1, toBits_lt h2]

theorem bndD_step (r : Regs) (x : ℕ × ℕ × ℕ) (hx : BndD r x) (hN : 0 < val (r iN)) (s1 : ℕ) :
    BndD r (dStep (val (r iN)) s1 x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  unfold dStep BndD
  split_ifs
  · exact ⟨h1, lt_of_le_of_lt (Nat.div_le_self _ _) h2, Nat.mod_lt _ hN⟩
  · exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) h1, lt_of_le_of_lt (Nat.div_le_self _ _) h2,
      Nat.mod_lt _ hN⟩

theorem setD_self (r : Regs) (h1 : (r iREM).length = (r iN).length)
    (h2 : (r iD).length = (r iN).length) (h3 : (r iTT).length = (r iN).length) :
    setD r (valsD r) = r := by
  funext k
  simp only [setD, valsD]
  by_cases j1 : k = iREM
  · subst j1; simp (config := {decide := true}) [Function.update_apply]; exact (word_eq h1 rfl).symm
  by_cases j2 : k = iD
  · subst j2; simp (config := {decide := true}) [Function.update_apply]; exact (word_eq h2 rfl).symm
  by_cases j3 : k = iTT
  · subst j3; simp (config := {decide := true}) [Function.update_apply]; exact (word_eq h3 rfl).symm
  simp [Function.update_apply, j1, j2, j3]

theorem divStepR_iter (r : Regs) (x : ℕ × ℕ × ℕ) (hx : BndD r x) (hN : 0 < val (r iN)) :
    ∀ j, divStepR^[j] (setD r x) = setD r ((dStep (val (r iN)) (val (r iS1)))^[j] x)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', divStepR_iter r x hx hN j]
    have hb : ∀ i, BndD r ((dStep (val (r iN)) (val (r iS1)))^[i] x) := by
      intro i
      induction i with
      | zero => exact hx
      | succ i ih => rw [Function.iterate_succ_apply']; exact bndD_step r _ ih hN _
    rw [divStepR, valsD_setD _ _ (hb j), setD_setD,
      setD_N, setD_other _ _ (by decide) (by decide) (by decide), Function.iterate_succ_apply']

theorem divStepR_cnt (r : Regs) (w : List Bool) :
    divStepR (Function.update r iCI w) = Function.update (divStepR r) iCI w := by
  have e : valsD (Function.update r iCI w) = valsD r := by
    simp (config := {decide := true}) [valsD, Function.update_apply]
  have e1 : Function.update r iCI w iN = r iN := by simp (config := {decide := true}) [Function.update_apply]
  have e2 : Function.update r iCI w iS1 = r iS1 := by simp (config := {decide := true}) [Function.update_apply]
  simp only [divStepR, e, e1, e2]
  funext k
  simp only [setD, e1]
  by_cases j0 : k = iCI
  · subst j0; simp (config := {decide := true}) [Function.update_apply]
  by_cases j1 : k = iREM
  · subst j1; simp (config := {decide := true}) [Function.update_apply]
  by_cases j2 : k = iD
  · subst j2; simp (config := {decide := true}) [Function.update_apply]
  by_cases j3 : k = iTT
  · subst j3; simp (config := {decide := true}) [Function.update_apply]
  simp [Function.update_apply, j0, j1, j2, j3]

theorem divI_cnt {r : Regs} (h : DivI r) (w : List Bool) : DivI (Function.update r iCI w) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  constructor <;> simp (config := {decide := true}) [Function.update_apply] <;> assumption

theorem divI_step {r : Regs} (h : DivI r) : DivI (divStepR r) := by
  have hN : 0 < val (r iN) := by have := h.ttv; omega
  have hb := bndD_step r (valsD r) ⟨val_lt _ |>.trans_le (by rw [h.lrem]),
    val_lt _ |>.trans_le (by rw [h.ld]), h.ttv⟩ hN (val (r iS1))
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  have b3' := lt_trans b3 (val_lt (r iN))
  constructor <;> simp (config := {decide := true}) [divStepR, setD, Function.update_apply] <;>
    first | assumption | rw [toBits_lt b3']; exact b3

/-- **The division loop** on registers. -/
theorem run_divLoop (r : Regs) (x : ℕ × ℕ × ℕ) (w : List Bool) (hI : DivI (setD r x))
    (hx : BndD r x) (hN : 0 < val (r iN)) :
    run (loop (reg iCI) divBody) (G (Function.update (setD r x) iCI w)) =
      G (Function.update (setD r ((dStep (val (r iN)) (val (r iS1)))^[w.length] x)) iCI []) := by
  rw [run_loopR iCI divBody divStepR DivI (fun r h => run_divBody r h) divStepR_cnt
    (fun r w h => divI_cnt h w) (fun r h => divI_step h) w _ hI, divStepR_iter r x hx hN]

/-- **The doubling loop** on registers. -/
theorem run_dblLoop (r : Regs) (w : List Bool) (hX : r iX = []) (L v : ℕ) (hD : r iD = toBits L v)
    (hv : v * 2 ^ w.length < 2 ^ L) :
    run (loop (reg iCI) dblBody) (G (Function.update r iCI w)) =
      G (Function.update (Function.update r iD (toBits L (v * 2 ^ w.length))) iCI []) := by
  rw [run_loopR iCI dblBody dblStep (fun r => r iX = []) (fun r h => run_dblBody r h) dblStep_cnt
    (fun r w h => by simp (config := {decide := true}) [Function.update_apply, h])
    (fun r h => by simp (config := {decide := true}) [dblStep, Function.update_apply, h]) w _ hX,
    dblStep_iter L w.length r v hD hv]

/-! ### One Euclid step -/

/-- The step for `r₁ ≠ 0`: `D := r₁ · 2^W`, the division, `U := t (N − 1) mod N`,
`X := s₀ + U mod N`, and the shift of the state. -/
def euBody : Prog NT :=
  cp (reg iD) (reg iR1) ⨾ cp (reg iCI) (reg iCW) ⨾ loop (reg iCI) dblBody ⨾
    cp (reg iREM) (reg iR0) ⨾ cp (reg iTT) (reg iZERO) ⨾ cp (reg iCI) (reg iCW1) ⨾
    loop (reg iCI) divBody ⨾
    map (uMl iU iTT iNM1 iN) mulModP ⨾ map (uAd iX iS0 iU iN) addModP ⨾
    cp (reg iR0) (reg iR1) ⨾ cp (reg iR1) (reg iREM) ⨾ cp (reg iS0) (reg iS1) ⨾
    cp (reg iS1) (reg iX) ⨾ clr (reg iX) ⨾ clr (reg iU) ⨾ clr (reg iREM) ⨾ clr (reg iD) ⨾
    clr (reg iTT)

/-- One round of the Euclid loop: the step if `0 < r₁`. -/
def outBody : Prog NT :=
  map (uLt rQ iZERO iR1) ltP ⨾ ifBit (reg rQ) (clr (reg rQ) ⨾ euBody) (clr (reg rQ))

/-- Write the Euclid state in the width of `N`. -/
def setE (r : Regs) (st : ℕ × ℕ × ℕ × ℕ) : Regs :=
  Function.update (Function.update (Function.update (Function.update r iR0
    (toBits (r iN).length st.1)) iR1 (toBits (r iN).length st.2.1)) iS0
    (toBits (r iN).length st.2.2.1)) iS1 (toBits (r iN).length st.2.2.2)

/-- The values of the Euclid state. -/
def valsE (r : Regs) : ℕ × ℕ × ℕ × ℕ := (val (r iR0), val (r iR1), val (r iS0), val (r iS1))

def eStepR (r : Regs) : Regs := setE r (eStep (val (r iN)) (valsE r))

/-- The registers around the Euclid loop. -/
structure OutI (W : ℕ) (r : Regs) : Prop where
  x : r iX = []
  u : r iU = []
  e : r iE = []
  rem : r iREM = []
  d : r iD = []
  tt : r iTT = []
  ci : r iCI = []
  q : r rQ = []
  ln : (r iN).length = 2 * W + 2
  n0 : r iN ≠ []
  nW : val (r iN) < 2 ^ W
  zero : r iZERO = toBits (2 * W + 2) 0
  nm1 : r iNM1 = toBits (2 * W + 2) (val (r iN) - 1)
  cw : (r iCW).length = W
  cw1 : (r iCW1).length = W + 1
  r0 : (r iR0).length = 2 * W + 2
  r1 : (r iR1).length = 2 * W + 2
  s0 : (r iS0).length = 2 * W + 2
  s1 : (r iS1).length = 2 * W + 2

theorem uLt_QZR_inj : Function.Injective (uLt rQ iZERO iR1) := by decide
theorem uMl_UTN_inj : Function.Injective (uMl iU iTT iNM1 iN) := by decide
theorem uAd_XSU_inj : Function.Injective (uAd iX iS0 iU iN) := by decide

theorem two_pow_le_L (W : ℕ) : 2 * 2 ^ W ≤ 2 ^ (2 * W + 2) := by
  calc 2 * 2 ^ W = 2 ^ (W + 1) := by ring
    _ ≤ 2 ^ (2 * W + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem run_outBody (W a : ℕ) (r : Regs) (h : OutI W r) (hE : EInv (val (r iN)) a (valsE r)) :
    run outBody (G r) = G (eStepR r) := by
  have hNW := h.nW
  have hN2 : 2 * val (r iN) ≤ 2 ^ (r iN).length := by
    rw [h.ln]; exact (Nat.mul_le_mul_left 2 hNW.le).trans (two_pow_le_L W)
  have hNpos : 0 < val (r iN) := lt_of_le_of_lt (Nat.zero_le _) hE.s1
  have hZ0 : r iZERO ≠ [] := by
    rw [h.zero]; intro h0; have := congrArg List.length h0; simp at this
  simp only [outBody, run_seq]
  rw [run_ltR _ uLt_QZR_inj rfl rfl rfl (uLt_hi _ _ _) _ (by rw [h.zero, h.r1]; simp) hZ0, run_ifBitR]
  simp only [Function.update_self, hd_cons, decide_eq_true_eq]
  have hzv : val (r iZERO) = 0 := by rw [h.zero, toBits_lt (by positivity)]
  rw [hzv]
  by_cases hr1 : 0 < val (r iR1)
  · rw [if_pos hr1]
    have hq : Function.update r rQ [] = r := by rw [← h.q]; exact Function.update_eq_self _ _
    have hr1W : val (r iR1) < 2 ^ W := lt_of_lt_of_le hE.lt (hE.le.trans hNW.le)
    have hr0W : val (r iR0) < 2 ^ W := lt_of_le_of_lt hE.le hNW
    simp only [euBody, run_seq]
    rw [run_clrR, Function.update_idem, hq, run_cpR, run_cpR]
    simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true]
    rw [run_dblLoop _ _ (by simp (config := {decide := true}) [Function.update_apply, h.x])
      (2 * W + 2) (val (r iR1)) (by simp only [Function.update_self]; exact word_eq (h.r1) rfl)
      (by
        rw [h.cw]
        calc val (r iR1) * 2 ^ W < 2 ^ W * 2 ^ W := Nat.mul_lt_mul_of_pos_right hr1W (by positivity)
          _ ≤ 2 ^ (2 * W + 2) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))]
    rw [h.cw, run_cpR, run_cpR, run_cpR]
    simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true,
      Function.update_self, Function.update_idem]
    set Q := Function.update (Function.update (Function.update (Function.update r iD
      (toBits (2 * W + 2) (val (r iR1) * 2 ^ W))) iCI []) iREM (r iR0)) iTT (r iZERO) with hQ
    have qN : Q iN = r iN := by simp (config := {decide := true}) [hQ, Function.update_apply]
    have qS1 : Q iS1 = r iS1 := by simp (config := {decide := true}) [hQ, Function.update_apply]
    have hd2 : val (r iR1) * 2 ^ W < 2 ^ (2 * W + 2) :=
      calc val (r iR1) * 2 ^ W < 2 ^ W * 2 ^ W := Nat.mul_lt_mul_of_pos_right hr1W (by positivity)
          _ ≤ 2 ^ (2 * W + 2) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hx0 : BndD Q (val (r iR0), val (r iR1) * 2 ^ W, 0) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [qN, h.ln]
      · exact hr0W.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
      · exact hd2
      · exact hNpos
    have e1 : Q iREM = r iR0 := by simp (config := {decide := true}) [hQ, Function.update_apply]
    have e2 : Q iD = toBits (2 * W + 2) (val (r iR1) * 2 ^ W) := by
      simp (config := {decide := true}) [hQ, Function.update_apply]
    have e3 : Q iTT = r iZERO := by simp (config := {decide := true}) [hQ, Function.update_apply]
    have hvq : valsD Q = (val (r iR0), val (r iR1) * 2 ^ W, 0) := by
      rw [valsD, e1, e2, e3, toBits_lt hd2, hzv]
    have hDI : DivI Q := by
      have f : ∀ j : Fin NR, j ≠ iD → j ≠ iCI → j ≠ iREM → j ≠ iTT → Q j = r j := by
        intro j h1 h2 h3 h4; simp [hQ, Function.update_apply, h1, h2, h3, h4]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [f _ (by decide) (by decide) (by decide) (by decide)]; exact h.x
      · rw [f _ (by decide) (by decide) (by decide) (by decide)]; exact h.u
      · rw [f _ (by decide) (by decide) (by decide) (by decide)]; exact h.e
      · rw [e1, qN, h.r0, h.ln]
      · rw [e2, qN, h.ln]; simp
      · rw [e3, qN, h.zero, h.ln]; simp
      · rw [qS1, qN, h.s1, h.ln]
      · rw [qN]; exact h.n0
      · rw [qN]; exact hN2
      · rw [e3, qN, hzv]; exact hNpos
      · rw [qS1, qN]; exact hE.s1
    have eQ : setD Q (val (r iR0), val (r iR1) * 2 ^ W, 0) = Q := by
      rw [← hvq]; exact setD_self Q (by rw [e1, qN, h.r0, h.ln]) (by rw [e2, qN, h.ln]; simp)
        (by rw [e3, qN, h.zero, h.ln]; simp)
    rw [← eQ, run_divLoop Q _ _ (by rw [eQ]; exact hDI) hx0 (by rw [qN]; exact hNpos), h.cw1,
      qN, qS1, dStep_result _ _ _ _ W hr1 hr0W]
    set t := val (r iR0) / val (r iR1) * val (r iS1) % val (r iN) with ht
    have htN : t < val (r iN) := Nat.mod_lt _ hNpos
    have htL : t < 2 ^ (r iN).length := lt_of_lt_of_le htN (val_lt _).le
    set P := Function.update (setD Q (val (r iR0) % val (r iR1), val (r iR1) / 2, t)) iCI []
      with hP
    have pf : ∀ j : Fin NR, j ≠ iD → j ≠ iCI → j ≠ iREM → j ≠ iTT → P j = r j := by
      intro j h1 h2 h3 h4; simp [hP, setD, hQ, Function.update_apply, h1, h2, h3, h4]
    have pN : P iN = r iN := pf _ (by decide) (by decide) (by decide) (by decide)
    have pTT : P iTT = toBits (r iN).length t := by
      simp (config := {decide := true}) [hP, setD, Function.update_apply, qN]
    have pREM : P iREM = toBits (r iN).length (val (r iR0) % val (r iR1)) := by
      simp (config := {decide := true}) [hP, setD, Function.update_apply, qN]
    have pNM1 : val (P iNM1) = val (r iN) - 1 := by
      rw [pf _ (by decide) (by decide) (by decide) (by decide), h.nm1, toBits_lt]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (hNW.trans (by
        calc 2 ^ W < 2 * 2 ^ W := by omega
          _ ≤ 2 ^ (2 * W + 2) := two_pow_le_L W))
    rw [run_mulR _ uMl_UTN_inj rfl rfl rfl rfl (uMl_hi _ _ _ _) _ (by rw [pTT, pN]; simp)
      (by rw [pN]; exact h.n0) (by rw [pTT, pN, toBits_lt htL]; exact htN) (by rw [pN]; exact hN2)]
    set U := mulModW (P iN) (P iTT) (P iNM1) with hU
    have hUv : val U = t * (val (r iN) - 1) % val (r iN) := by
      rw [hU, val_mulModW _ _ (by rw [pN]; omega), pN, pTT, pNM1, toBits_lt htL]
    have hUl : U.length = (r iN).length := by rw [hU, length_mulModW, pN]
    have pS0 : P iS0 = r iS0 := pf _ (by decide) (by decide) (by decide) (by decide)
    rw [run_adR _ uAd_XSU_inj rfl rfl rfl rfl (uAd_hi _ _ _ _) _
      (by simp (config := {decide := true}) [Function.update_apply, pS0, pN, h.s0, h.ln])
      (by simp (config := {decide := true}) [Function.update_apply, hUl, pN])
      (by simp (config := {decide := true}) [Function.update_apply, pN, h.n0])
      (by simp (config := {decide := true}) [Function.update_apply, pS0, pN]; exact hE.s0)
      (by simp (config := {decide := true}) [Function.update_apply, pN, hUv]; exact Nat.mod_lt _ hNpos)
      (by simp (config := {decide := true}) [Function.update_apply, pN, hN2])]
    rw [run_cpR, run_cpR, run_cpR, run_cpR, run_clrR, run_clrR, run_clrR, run_clrR, run_clrR]
    have hes : eStep (val (r iN)) (valsE r) = (val (r iR1), val (r iR0) % val (r iR1), val (r iS1),
        (val (r iS0) + t * (val (r iN) - 1) % val (r iN)) % val (r iN)) := by
      unfold eStep valsE; dsimp only; rw [if_neg (by omega)]
    have pR1 : P iR1 = r iR1 := pf _ (by decide) (by decide) (by decide) (by decide)
    have pS1 : P iS1 = r iS1 := pf _ (by decide) (by decide) (by decide) (by decide)
    have eX : addModW (P iN) (P iS0) U = toBits (r iN).length
        ((val (r iS0) + t * (val (r iN) - 1) % val (r iN)) % val (r iN)) := by
      rw [addModW, pN, pS0, hUv]
    congr 1
    rw [eStepR, hes]
    funext k
    simp only [setE]
    by_cases j1 : k = iR0
    · subst j1; simp (config := {decide := true}) [Function.update_apply, pR1]
      exact word_eq (by rw [h.r1]; exact h.ln.symm) rfl
    by_cases j2 : k = iR1
    · subst j2; simp (config := {decide := true}) [Function.update_apply, pREM]
    by_cases j3 : k = iS0
    · subst j3; simp (config := {decide := true}) [Function.update_apply, pS1]
      exact word_eq (by rw [h.s1]; exact h.ln.symm) rfl
    by_cases j4 : k = iS1
    · subst j4; simp (config := {decide := true}) [Function.update_apply, eX]
    by_cases j5 : k = iX
    · subst j5; simp (config := {decide := true}) [Function.update_apply, h.x]
    by_cases j6 : k = iU
    · subst j6; simp (config := {decide := true}) [Function.update_apply, h.u]
    by_cases j7 : k = iREM
    · subst j7; simp (config := {decide := true}) [Function.update_apply, h.rem]
    by_cases j8 : k = iD
    · subst j8; simp (config := {decide := true}) [Function.update_apply, h.d]
    by_cases j9 : k = iTT
    · subst j9; simp (config := {decide := true}) [Function.update_apply, h.tt]
    by_cases j10 : k = iCI
    · subst j10; simp (config := {decide := true}) [Function.update_apply, hP, h.ci]
    simp only [Function.update_apply, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, if_false]
    exact pf k j8 j10 j7 j9
  · rw [if_neg hr1, run_clrR]
    have hq : Function.update r rQ [] = r := by rw [← h.q]; exact Function.update_eq_self _ _
    rw [Function.update_idem, hq]
    have h0 : val (r iR1) = 0 := by omega
    congr 1
    have : eStep (val (r iN)) (valsE r) = valsE r := eStep_fix (by simp [valsE, h0])
    rw [eStepR, this]
    funext k
    simp only [setE, valsE]
    by_cases j1 : k = iR0
    · subst j1; simp (config := {decide := true}) [Function.update_apply]; exact word_eq (by rw [h.r0, h.ln]) rfl
    by_cases j2 : k = iR1
    · subst j2; simp (config := {decide := true}) [Function.update_apply]; exact word_eq (by rw [h.r1, h.ln]) rfl
    by_cases j3 : k = iS0
    · subst j3; simp (config := {decide := true}) [Function.update_apply]; exact word_eq (by rw [h.s0, h.ln]) rfl
    by_cases j4 : k = iS1
    · subst j4; simp (config := {decide := true}) [Function.update_apply]; exact word_eq (by rw [h.s1, h.ln]) rfl
    simp [Function.update_apply, j1, j2, j3, j4]

/-! ### The Euclid loop -/

theorem setE_N (r : Regs) (st : ℕ × ℕ × ℕ × ℕ) : setE r st iN = r iN := by
  simp (config := {decide := true}) [setE, Function.update_apply]

theorem setE_other (r : Regs) (st : ℕ × ℕ × ℕ × ℕ) {j : Fin NR} (h1 : j ≠ iR0) (h2 : j ≠ iR1)
    (h3 : j ≠ iS0) (h4 : j ≠ iS1) : setE r st j = r j := by
  simp [setE, Function.update_apply, h1, h2, h3, h4]

theorem setE_setE (r : Regs) (x y : ℕ × ℕ × ℕ × ℕ) : setE (setE r x) y = setE r y := by
  have hN := setE_N r x
  funext j
  simp only [setE, hN]
  by_cases j1 : j = iR0
  · subst j1; simp (config := {decide := true}) [Function.update_apply]
  by_cases j2 : j = iR1
  · subst j2; simp (config := {decide := true}) [Function.update_apply]
  by_cases j3 : j = iS0
  · subst j3; simp (config := {decide := true}) [Function.update_apply]
  by_cases j4 : j = iS1
  · subst j4; simp (config := {decide := true}) [Function.update_apply]
  simp [Function.update_apply, j1, j2, j3, j4]

theorem valsE_setE (r : Regs) (st : ℕ × ℕ × ℕ × ℕ) (h1 : st.1 < 2 ^ (r iN).length)
    (h2 : st.2.1 < 2 ^ (r iN).length) (h3 : st.2.2.1 < 2 ^ (r iN).length)
    (h4 : st.2.2.2 < 2 ^ (r iN).length) : valsE (setE r st) = st := by
  simp (config := {decide := true}) only [valsE, setE, Function.update_apply, if_true]
  simp (config := {decide := true})
  rw [toBits_lt h1, toBits_lt h2, toBits_lt h3, toBits_lt h4]

theorem eStepR_cnt (r : Regs) (w : List Bool) :
    eStepR (Function.update r iCO w) = Function.update (eStepR r) iCO w := by
  have e : valsE (Function.update r iCO w) = valsE r := by
    simp (config := {decide := true}) [valsE, Function.update_apply]
  have e1 : Function.update r iCO w iN = r iN := by
    simp (config := {decide := true}) [Function.update_apply]
  simp only [eStepR, e, e1]
  funext k
  simp only [setE, e1]
  by_cases j0 : k = iCO
  · subst j0; simp (config := {decide := true}) [Function.update_apply]
  by_cases j1 : k = iR0
  · subst j1; simp (config := {decide := true}) [Function.update_apply]
  by_cases j2 : k = iR1
  · subst j2; simp (config := {decide := true}) [Function.update_apply]
  by_cases j3 : k = iS0
  · subst j3; simp (config := {decide := true}) [Function.update_apply]
  by_cases j4 : k = iS1
  · subst j4; simp (config := {decide := true}) [Function.update_apply]
  simp [Function.update_apply, j0, j1, j2, j3, j4]

/-- The invariant of the Euclid loop for `a`. -/
def LoopI (W a : ℕ) (r : Regs) : Prop := OutI W r ∧ EInv (val (r iN)) a (valsE r)

theorem outI_setE {W : ℕ} {r : Regs} (h : OutI W r) (st : ℕ × ℕ × ℕ × ℕ) : OutI W (setE r st) := by
  have f : ∀ j : Fin NR, j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → setE r st j = r j :=
    fun j h1 h2 h3 h4 => setE_other r st h1 h2 h3 h4
  have hN := setE_N r st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [hN]) <;>
    (try rw [f _ (by decide) (by decide) (by decide) (by decide)]) <;>
    (try simp (config := {decide := true}) only [setE, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, length_toBits])
  exacts [h.x, h.u, h.e, h.rem, h.d, h.tt, h.ci, h.q, h.ln, h.n0, h.nW, h.zero, h.nm1, h.cw, h.cw1,
    h.ln, h.ln, h.ln, h.ln]

theorem loopI_step {W a : ℕ} {r : Regs} (h : LoopI W a r) : LoopI W a (eStepR r) := by
  obtain ⟨hO, hE⟩ := h
  have hE' := eInv_step hE
  have hNL : val (r iN) < 2 ^ (r iN).length := val_lt _
  have b : ∀ x : ℕ, x ≤ val (r iN) → x < 2 ^ (r iN).length := fun x hx => lt_of_le_of_lt hx hNL
  refine ⟨outI_setE hO _, ?_⟩
  rw [eStepR, setE_N, valsE_setE _ _ (b _ hE'.le) (b _ (hE'.lt.trans_le hE'.le).le)
    (b _ hE'.s0.le) (b _ hE'.s1.le)]
  exact hE'

theorem eStepR_iter (W a : ℕ) (r : Regs) (h : LoopI W a r) :
    ∀ n, eStepR^[n] r = setE r ((eStep (val (r iN)))^[n] (valsE r)) := by
  have hNL : val (r iN) < 2 ^ (r iN).length := val_lt _
  have b : ∀ x : ℕ, x ≤ val (r iN) → x < 2 ^ (r iN).length := fun x hx => lt_of_le_of_lt hx hNL
  have hsetE : setE r (valsE r) = r := by
    funext k
    simp only [setE, valsE]
    by_cases j1 : k = iR0
    · subst j1; simp (config := {decide := true}) [Function.update_apply]
      exact (word_eq (by rw [h.1.r0, h.1.ln]) rfl).symm
    by_cases j2 : k = iR1
    · subst j2; simp (config := {decide := true}) [Function.update_apply]
      exact (word_eq (by rw [h.1.r1, h.1.ln]) rfl).symm
    by_cases j3 : k = iS0
    · subst j3; simp (config := {decide := true}) [Function.update_apply]
      exact (word_eq (by rw [h.1.s0, h.1.ln]) rfl).symm
    by_cases j4 : k = iS1
    · subst j4; simp (config := {decide := true}) [Function.update_apply]
      exact (word_eq (by rw [h.1.s1, h.1.ln]) rfl).symm
    simp [Function.update_apply, j1, j2, j3, j4]
  intro n
  induction n with
  | zero => exact hsetE.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hE := eInv_iter (N := val (r iN)) (a := a) n h.2
    rw [eStepR, setE_N, valsE_setE _ _ (b _ hE.le) (b _ (hE.lt.trans_le hE.le).le)
      (b _ hE.s0.le) (b _ hE.s1.le), setE_setE, Function.iterate_succ_apply']

/-- **The Euclid loop** on registers. -/
theorem run_euLoop (W a : ℕ) (r : Regs) (h : LoopI W a r) (w : List Bool) :
    run (loop (reg iCO) outBody) (G (Function.update r iCO w)) =
      G (Function.update (setE r ((eStep (val (r iN)))^[w.length] (valsE r))) iCO []) := by
  rw [run_loopR iCO outBody eStepR (LoopI W a) (fun r h => run_outBody W a r h.1 h.2) eStepR_cnt
    (fun r w h => ?_) (fun r h => loopI_step h) w r h, eStepR_iter W a r h]
  have e : valsE (Function.update r iCO w) = valsE r := by
    simp (config := {decide := true}) [valsE, Function.update_apply]
  have e1 : Function.update r iCO w iN = r iN := by
    simp (config := {decide := true}) [Function.update_apply]
  refine ⟨?_, by rw [e, e1]; exact h.2⟩
  have f : ∀ j : Fin NR, j ≠ iCO → Function.update r iCO w j = r j :=
    fun j hj => Function.update_of_ne hj _ _
  obtain ⟨hO, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [f _ (by decide)]) <;> (try rw [f _ (by decide)])
  exacts [hO.x, hO.u, hO.e, hO.rem, hO.d, hO.tt, hO.ci, hO.q, hO.ln, hO.n0, hO.nW, hO.zero, hO.nm1,
    hO.cw, hO.cw1, hO.r0, hO.r1, hO.s0, hO.s1]

/-! ### The output loop: the `W` low bits of `s₀` -/

/-- Shift the first bit of `X` into `OUT`, drop it from `X`. -/
def pushBody : Prog NT := Tape.Prog.push (reg iOUT) (reg iX) ⨾ prim (.tail (reg iX))

def pushStep (r : Regs) : Regs :=
  Function.update (Function.update r iOUT ((r iOUT ++ [hd (r iX)]).tail)) iX (r iX).tail

theorem run_pushBody (r : Regs) : run pushBody (G r) = G (pushStep r) := by
  simp only [pushBody, run_seq]
  rw [run_pushR', run_tailR]
  simp (config := {decide := true}) only [Function.update_of_ne, ne_eq, not_false_eq_true, pushStep]

theorem pushStep_cnt (r : Regs) (w : List Bool) :
    pushStep (Function.update r iCI w) = Function.update (pushStep r) iCI w := by
  have h1 : iOUT ≠ iCI := by decide
  have h2 : iX ≠ iCI := by decide
  simp only [pushStep, Function.update_of_ne h1, Function.update_of_ne h2]
  rw [Function.update_comm h1.symm, Function.update_comm h2.symm]

theorem pushStep_iter (a b : List Bool) : ∀ (j : ℕ) (r : Regs), r iX = b → r iOUT = a →
    pushStep^[j] r = Function.update (Function.update r iOUT ((a ++ heads j b).drop j)) iX
      (b.drop j)
  | 0, r, hb, ha => by
    simp only [Function.iterate_zero, id, List.drop_zero, heads, List.range_zero, List.map_nil,
      List.append_nil]
    rw [← hb, ← ha]; simp
  | j + 1, r, hb, ha => by
    rw [Function.iterate_succ_apply', pushStep_iter a b j r hb ha, pushStep]
    have hXO : iX ≠ iOUT := by decide
    have hl : j ≤ (a ++ heads j b).length := by simp [length_heads]
    have key : ((a ++ heads j b).drop j ++ [hd (b.drop j)]).tail =
        (a ++ heads (j + 1) b).drop (j + 1) := by
      rw [heads_succ, ← List.append_assoc, ← List.tail_drop, List.drop_append_of_le_length hl]
    simp only [Function.update_self, Function.update_of_ne hXO, Function.update_of_ne hXO.symm,
      List.tail_drop, key]
    funext t
    by_cases h1 : t = iOUT
    · subst h1; simp [Function.update_apply, hXO.symm]
    · by_cases h2 : t = iX
      · subst h2; simp [Function.update_apply, hXO]
      · simp [Function.update_apply, h1, h2]

/-! ### The program -/

/-- The main part (in the `NoGrow` fragment): set up `N − 1`, `(r₀, r₁, s₀, s₁) = (N, a mod N, 0, 1)`,
run `K` Euclid rounds, `FLAG := [r₀ = 1]`, `OUT :=` the `W` low bits of `s₀`. -/
def main : Prog NT :=
  map (uSb iNM1 iN iONE) subP ⨾ cp (reg iR0) (reg iN) ⨾ map (uMl iR1 iONE iA iN) mulModP ⨾
    cp (reg iS0) (reg iZERO) ⨾ cp (reg iS1) (reg iONE) ⨾ cp (reg iCO) (reg iN) ⨾
    loop (reg iCO) outBody ⨾ eqInto iFLAG iR0 iONE ⨾
    cp (reg iX) (reg iS0) ⨾ cp (reg iOUT) (reg iCW) ⨾ cp (reg iCI) (reg iCW) ⨾
    loop (reg iCI) pushBody ⨾ clr (reg iX)

/-- The registers at the start of `main`. -/
structure Start (W a N : ℕ) (r : Regs) : Prop where
  a : r iA = toBits (2 * W + 2) a
  n : r iN = toBits (2 * W + 2) N
  one : r iONE = toBits (2 * W + 2) 1
  zero : r iZERO = toBits (2 * W + 2) 0
  t1 : r rT1 = [true]
  f1 : r rF1 = [false]
  cw : (r iCW).length = W
  cw1 : (r iCW1).length = W + 1
  blank : ∀ j ∈ [iX, iU, iE, iREM, iD, iTT, iCI, rQ, iR0, iR1, iS0, iS1, iNM1, iCO], r j = []

theorem noGrow_main : main.NoGrow := rfl
theorem coinFree_main : main.CoinFree := rfl
theorem wf_main : main.WF := wf_of_wfB (by decide)

theorem uSb_NM1_inj : Function.Injective (uSb iNM1 iN iONE) := by decide
theorem uMl_R1_inj : Function.Injective (uMl iR1 iONE iA iN) := by decide
theorem uLt_QRO_inj : Function.Injective (uLt rQ iR0 iONE) := by decide
theorem uLt_QOR_inj : Function.Injective (uLt rQ iONE iR0) := by decide

theorem run_main (W a N : ℕ) (hN1 : 1 < N) (hNW : N < 2 ^ W) (haW : a < 2 ^ W) (r : Regs) (h : Start W a N r) :
    ∃ r', run main (G r) = G r' ∧ r' iFLAG = [decide (Nat.Coprime a N)] ∧
      (Nat.Coprime a N → (r' iOUT).length = W ∧ val (r' iOUT) * a % N = 1) := by
  have hb := h.blank
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
  obtain ⟨bX, bU, bE, bREM, bD, bTT, bCI, bQ, bR0, bR1, bS0, bS1, bNM1, bCO⟩ := hb
  have hWL : 2 ^ W ≤ 2 ^ (2 * W + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNL : N < 2 ^ (2 * W + 2) := lt_of_lt_of_le hNW hWL
  have vN : val (r iN) = N := by rw [h.n, toBits_lt hNL]
  have vONE : val (r iONE) = 1 := by rw [h.one, toBits_lt (by omega)]
  have lN : (r iN).length = 2 * W + 2 := by rw [h.n, length_toBits]
  have hN2 : 2 * val (r iN) ≤ 2 ^ (r iN).length := by
    rw [vN, lN]; exact (Nat.mul_le_mul_left 2 hNW.le).trans (two_pow_le_L W)
  have hN0 : r iN ≠ [] := by intro h0; rw [h0] at lN; simp at lN
  simp only [main, run_seq]
  rw [run_subR _ uSb_NM1_inj rfl rfl rfl (uSb_hi _ _ _) _ (by rw [h.n, h.one]; simp), run_cpR,
    run_mulR _ uMl_R1_inj rfl rfl rfl rfl (uMl_hi _ _ _ _) _
      (by simp (config := {decide := true}) [Function.update_apply, h.one, lN])
      (by simp (config := {decide := true}) [Function.update_apply, hN0])
      (by simp (config := {decide := true}) [Function.update_apply, vONE, vN]; omega)
      (by simp (config := {decide := true}) [Function.update_apply, hN2]),
    run_cpR, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
    not_false_eq_true]
  set R1 := Function.update (Function.update (Function.update (Function.update (Function.update r
    iNM1 (subW (r iN) (r iONE))) iR0 (r iN)) iR1 (mulModW (r iN) (r iONE) (r iA))) iS0 (r iZERO))
    iS1 (r iONE) with hR1
  have f : ∀ j : Fin NR, j ≠ iNM1 → j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → R1 j = r j := by
    intro j h1 h2 h3 h4 h5; simp [hR1, Function.update_apply, h1, h2, h3, h4, h5]
  have rN : R1 iN = r iN := f _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have vA : val (r iA) = a := by rw [h.a, toBits_lt (lt_of_lt_of_le haW hWL)]
  have vR1 : val (mulModW (r iN) (r iONE) (r iA)) = a % N := by
    rw [val_mulModW _ _ (by omega), vONE, vA, vN, one_mul]
  have hvals : valsE R1 = (N, a % N, 0, 1) := by
    simp (config := {decide := true}) only [valsE, hR1, Function.update_apply, if_true, if_false]
    simp (config := {decide := true})
    rw [vN, vR1, h.zero, h.one, toBits_lt (by positivity), toBits_lt (by omega)]
    simp
  have hLI : LoopI W a R1 := by
    refine ⟨?_, by rw [hvals, rN, vN]; exact eInv_init hN1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try rw [f _ (by decide) (by decide) (by decide) (by decide) (by decide)])
    exacts [bX, bU, bE, bREM, bD, bTT, bCI, bQ, lN, hN0, vN ▸ hNW, h.zero,
      by simp (config := {decide := true}) [hR1, Function.update_apply]
         exact word_eq (by rw [length_subW, lN]) (by rw [val_subW_of_le (by rw [h.n, h.one]; simp)
           (by rw [vONE, vN]; omega), vN, vONE]),
      h.cw, h.cw1,
      by simp (config := {decide := true}) [hR1, Function.update_apply, lN],
      by simp (config := {decide := true}) [hR1, Function.update_apply, lN, length_mulModW],
      by simp (config := {decide := true}) [hR1, Function.update_apply, h.zero],
      by simp (config := {decide := true}) [hR1, Function.update_apply, h.one]]
  rw [run_euLoop W a R1 hLI, hvals, rN, vN, lN]
  set st := (eStep N)^[2 * W + 2] (N, a % N, 0, 1) with hst
  have hE : EInv N a st := eInv_iter _ (eInv_init hN1)
  obtain ⟨hg, hc, hs0⟩ := eStep_result (a := a) hN1 hNW
  rw [← hst] at hg hc hs0
  set F := Function.update (setE R1 st) iCO [] with hF
  have ff : ∀ j : Fin NR, j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → j ≠ iCO → F j = R1 j := by
    intro j h1 h2 h3 h4 h5; simp [hF, setE, Function.update_apply, h1, h2, h3, h4, h5]
  have fR0 : F iR0 = toBits (2 * W + 2) st.1 := by
    simp (config := {decide := true}) [hF, setE, Function.update_apply, rN, lN]
  have fS0 : F iS0 = toBits (2 * W + 2) st.2.2.1 := by
    simp (config := {decide := true}) [hF, setE, Function.update_apply, rN, lN]
  have fONE : F iONE = r iONE := by
    rw [ff _ (by decide) (by decide) (by decide) (by decide) (by decide),
      f _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have fr : ∀ j : Fin NR, j ≠ iR0 → j ≠ iR1 → j ≠ iS0 → j ≠ iS1 → j ≠ iCO → j ≠ iNM1 → F j = r j :=
    fun j h1 h2 h3 h4 h5 h6 => by rw [ff j h1 h2 h3 h4 h5, f j h6 h1 h2 h3 h4]
  have hst1 : st.1 < 2 ^ (2 * W + 2) := lt_of_le_of_lt hE.le hNL
  rw [run_eqInto iFLAG iR0 iONE uLt_QRO_inj uLt_QOR_inj (by decide) (by decide) (by decide)
    (by decide) (by decide) F
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bQ)
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.t1)
    (by rw [fr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.f1)
    (by rw [fR0, fONE, h.one]; simp)
    (by rw [fR0]; intro h0; have := congrArg List.length h0; simp at this)]
  rw [run_cpR, run_cpR, run_cpR]
  simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
    not_false_eq_true]
  have fCW : F iCW = r iCW := fr _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rw [run_loopR iCI pushBody pushStep (fun _ => True) (fun r _ => run_pushBody r) pushStep_cnt
    (fun _ _ _ => trivial) (fun _ _ => trivial) (F iCW) _ trivial,
    pushStep_iter (F iCW) (F iS0) _ _ (by simp (config := {decide := true}) [Function.update_apply])
      (by simp (config := {decide := true}) [Function.update_apply]), run_clrR]
  have hout : (F iCW ++ heads (F iCW).length (F iS0)).drop (F iCW).length = toBits W st.2.2.1 := by
    rw [List.drop_left, fCW, h.cw, fS0,
      heads_eq_take (by simp; omega), take_toBits W (2 * W + 2) _ (by omega)]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
      not_false_eq_true]
    rw [fR0, fONE, h.one, toBits_lt hst1, toBits_lt (by omega), hg]
  · intro hco
    simp (config := {decide := true}) only [Function.update_of_ne, Function.update_self, ne_eq,
      not_false_eq_true]
    rw [hout]
    refine ⟨length_toBits _ _, ?_⟩
    rw [toBits_lt (lt_trans hs0 hNW)]
    have h1 : st.1 = 1 := hg.trans hco
    rw [h1, Nat.cast_one] at hc
    have : Fact (1 < N) := ⟨hN1⟩
    have := congrArg ZMod.val hc
    rw [ZMod.val_one, ← Nat.cast_mul, ZMod.val_natCast] at this
    exact this.symm

/-! ### The prefix and the whole program -/

open Foundations.NumberKit in
/-- Widen `a` and `N` to `K = 2W + 2` bits and write the constants. -/
def pre (W : ℕ) : Prog NT :=
  emitW (reg iA) (List.replicate (W + 2) false) ⨾ emitW (reg iN) (List.replicate (W + 2) false) ⨾
    emitW (reg iONE) (toBits (2 * W + 2) 1) ⨾ emitW (reg iZERO) (toBits (2 * W + 2) 0) ⨾
    emitW (reg rT1) [true] ⨾ emitW (reg rF1) [false] ⨾
    emitW (reg iCW) (List.replicate W false) ⨾ emitW (reg iCW1) (List.replicate (W + 1) false)

/-- **The modular-inverse program** for `W`-bit inputs. -/
def invProg (W : ℕ) : Prog NT := pre W ⨾ main

theorem val_append_rep : ∀ (w : List Bool) (n : ℕ), val (w ++ List.replicate n false) = val w
  | [], n => by simpa [zeroW] using val_zeroW n
  | b :: w, n => by simp [val_append_rep w n]

theorem widen_eq {W v : ℕ} (hv : v < 2 ^ W) :
    toBits W v ++ List.replicate (W + 2) false = toBits (2 * W + 2) v :=
  word_eq (by simp; omega) (by rw [val_append_rep, toBits_lt hv])

theorem input_eq (W a N : ℕ) :
    Function.update (inputStore (reg iA) (toBits W a)) (reg iN) (toBits W N) =
      G (Function.update (Function.update (fun _ => []) iA (toBits W a)) iN (toBits W N)) := by
  rw [← update_G, ← update_G, G_blank]; rfl

/-- **The program computes the flag and the inverse.** -/
theorem run_invProg (W a N : ℕ) (ha : a < 2 ^ W) (hNW : N < 2 ^ W) (hN1 : 1 < N) :
    run (invProg W) (Function.update (inputStore (reg iA) (toBits W a)) (reg iN) (toBits W N))
        (reg iFLAG) = [decide (Nat.Coprime a N)] ∧
      (Nat.Coprime a N →
        (run (invProg W) (Function.update (inputStore (reg iA) (toBits W a)) (reg iN)
          (toBits W N)) (reg iOUT)).length = W ∧
        val (run (invProg W) (Function.update (inputStore (reg iA) (toBits W a)) (reg iN)
          (toBits W N)) (reg iOUT)) * a % N = 1) := by
  rw [input_eq]
  simp only [invProg, pre, run_seq]
  rw [run_emitR, run_emitR, run_emitR, run_emitR, run_emitR, run_emitR, run_emitR, run_emitR]
  have key : ∀ r1, Start W a N r1 → run main (G r1) (reg iFLAG) = [decide (Nat.Coprime a N)] ∧
      (Nat.Coprime a N → (run main (G r1) (reg iOUT)).length = W ∧
        val (run main (G r1) (reg iOUT)) * a % N = 1) := fun r1 h1 => by
    obtain ⟨r', hr', hf, ho⟩ := run_main W a N hN1 hNW ha r1 h1
    rw [hr', G_reg, G_reg]
    exact ⟨hf, ho⟩
  apply key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [Function.update_self, Function.update_of_ne, ne_eq,
      not_false_eq_true, List.nil_append, List.length_replicate]
  · exact widen_eq ha
  · exact widen_eq hNW
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp (config := {decide := true})

/-! ### Bounds -/

theorem loopFree_pre (W : ℕ) : (pre W).LoopFree := by
  simp only [pre, Prog.LoopFree, loopFree_emitW, and_self]

theorem pcount_pre (W : ℕ) : (pre W).pcount = 8 * W + 19 := by
  simp only [pre, Prog.pcount, pcount_emitW, length_toBits, List.length_replicate,
    List.length_cons, List.length_nil]
  ring

theorem coinFree_invProg (W : ℕ) : (invProg W).CoinFree := by
  refine coinFree_seq ?_ coinFree_main
  simp only [pre]
  repeat' (first | exact Foundations.NumberKit.coinFree_emitW _ _ |
    refine coinFree_seq (Foundations.NumberKit.coinFree_emitW _ _) ?_)

theorem wf_invProg (W : ℕ) : (invProg W).WF := by
  refine ⟨?_, wf_main⟩
  simp only [pre]
  repeat' (first | exact Foundations.NumberKit.wf_emitW _ _ |
    refine ⟨Foundations.NumberKit.wf_emitW _ _, ?_⟩)

/-- **The bounds of the program**: with `X = W + 1` and `D = tbD main`,
`timeBound + lenBound + size ≤ (2015 + tbC main · 21^D + size main) X^{D+2}`. -/
theorem bounds_invProg (W : ℕ) :
    Prog.timeBound (invProg W) W + Prog.lenBound (invProg W) W + (invProg W).size ≤
      (2015 + Prog.tbC main * 21 ^ Prog.tbD main + main.size) * (W + 1) ^ (Prog.tbD main + 2) := by
  set X := W + 1 with hX
  set D := Prog.tbD main with hD
  have hX1 : 1 ≤ X := by omega
  have hD1 : 1 ≤ D := Prog.one_le_tbD main
  have hpc : (pre W).pcount ≤ 19 * X := by rw [pcount_pre]; omega
  have t1 := Prog.timeBound_le_pcount _ (loopFree_pre W) W
  have l1 := Prog.lenBound_le_pcount _ (loopFree_pre W) W
  have s1 := size_le_pcount _ (loopFree_pre W)
  set L1 := Prog.lenBound (pre W) W with hL1
  have t2 := Prog.timeBound_le main noGrow_main L1
  have l2 := Prog.lenBound_eq main noGrow_main L1
  have eT : Prog.timeBound (invProg W) W = Prog.timeBound (pre W) W + Prog.timeBound main L1 := rfl
  have eL : Prog.lenBound (invProg W) W = Prog.lenBound main L1 := rfl
  have eS : (invProg W).size = (pre W).size + main.size := rfl
  rw [eT, eL, eS, l2]
  have hXX : X ≤ X ^ (D + 2) := Nat.le_self_pow (by omega) _
  have hX2 : X * X ≤ X ^ (D + 2) := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hX1 (by omega)
  have hXD : X ^ D ≤ X ^ (D + 2) := Nat.pow_le_pow_right hX1 (by omega)
  have a1 : (pre W).pcount * (2 * (W + (pre W).pcount) + 5) ≤ 855 * X ^ (D + 2) := by
    have : (pre W).pcount * (2 * (W + (pre W).pcount) + 5) ≤ 19 * X * (45 * X) :=
      Nat.mul_le_mul hpc (by omega)
    nlinarith
  have a2 : (L1 + 1) ^ D ≤ 21 ^ D * X ^ D := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) D
  have a3 : Prog.tbC main * (L1 + 1) ^ D ≤ Prog.tbC main * 21 ^ D * X ^ (D + 2) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (a2.trans (Nat.mul_le_mul_left _ hXD))
  have a4 : L1 ≤ 20 * X ^ (D + 2) := by omega
  have a5 : (pre W).size ≤ 1140 * X ^ (D + 2) := by omega
  have a6 : main.size ≤ main.size * X ^ (D + 2) := Nat.le_mul_of_pos_right _ (by positivity)
  have : (2015 + Prog.tbC main * 21 ^ D + main.size) * X ^ (D + 2) =
      855 * X ^ (D + 2) + Prog.tbC main * 21 ^ D * X ^ (D + 2) + 20 * X ^ (D + 2) +
        1140 * X ^ (D + 2) + main.size * X ^ (D + 2) := by ring
  rw [this]
  have hL1 : L1 ≤ 20 * X ^ (D + 2) := a4
  linarith

/-! ### `InvModProg` -/

/-- **A modular-inverse program, polynomial in the width**: extended Euclid with restoring
division, on `47` tapes, `timeBound + lenBound + size ≤ (2015 + tbC · 21^D + size) (W + 1)^{D+2}`. -/
theorem invModProg : InvModProg := by
  refine ⟨2015 + Prog.tbC main * 21 ^ Prog.tbD main + main.size, Prog.tbD main + 2, fun W => ?_⟩
  refine ⟨NT, invProg W, reg iA, reg iN, reg iFLAG, reg iOUT, by show 47 ≤ _; omega,
    by decide, wf_invProg W, coinFree_invProg W, fun a N ha hN hN1 => run_invProg W a N ha hN hN1,
    bounds_invProg W⟩

end Foundations.RSATDF.InvModP
