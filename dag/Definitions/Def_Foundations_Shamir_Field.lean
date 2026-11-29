import Definitions.Def_Foundations_Impl_OTP
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Shamir's secret sharing over a field of characteristic `2`: the mathematics

Boneh–Shoup (v0.6), Section 22.1.1 (p. 927): Shamir's `t`-out-of-`N` scheme shares `α` by a random
polynomial `f` of degree `< t` with `f(0) = α`, the shares being the values `f(x_i)` at `N`
distinct nonzero points, and recovers `α` from `t` shares by Lagrange interpolation at `0`. The
book works over `ℤ_q`; this file works over any field `F` with a `ZMod 2`-basis
`B : Fin k → F` (so `|F| = 2^k`), which is what an algorithm with fair coins can sample from
exactly (see `Def_Foundations_Impl_Shamir` for why `ℤ_q` with an odd prime `q` cannot be used).
Everything here is about functions; nothing here is about machines.

* **Bits.** `bits B x` is the coordinate word of `x` in the basis `B` (`k` bits), `ofBits B v` the
  element with coordinates `v`; they are inverse (`ofBits_bits`, `bits_ofBits`), and `bits` turns
  addition into XOR of words (`bits_add`).
* **Linear combinations.** `lin cs w = ∑ w_i c_i` (the bits of `w` select constants of `cs`).
  `cxorW acc w cws` is the same thing on words: for every bit of `w` that is set, XOR the
  corresponding constant word into `acc`. `cxorW_bits`: on bit encodings it computes
  `bits (a + lin cs w)`. This is all the arithmetic the machines do: every multiplication in the
  scheme is a multiplication by a constant, which is `ZMod 2`-linear.
* **Evaluation points.** `pt B i` is the element whose coordinate word is the `k`-bit binary
  representation of `i`; on `1 … 2^k - 1` the points are distinct and nonzero (`pt_injOn`,
  `pt_ne_zero`).
* **The share of a coin word.** A word `w` of `(t-1) k` coins is read as `t - 1` coefficients
  `a_1, …, a_{t-1}` (`k` bits each, `coeffs`). The share of `α` at point `x` is
  `α + lin (csG B x (t-1) 1) w = α + ∑ a_m x^m` (`lin_csG`).
* **Correctness** (`lagrange_combine`): if `|J| = t`, then
  `∑_{j ∈ J} f(x_j) ∏_{i ∈ J ∖ {j}} (x_j - x_i)⁻¹ (-x_i) = f(0)` for `f = α + ∑_{m<t} a_m X^m`
  (Mathlib's `Lagrange.eq_interpolate`).
* **Privacy** (`exists_shift`): if `|J| = t - 1` and the points are distinct and nonzero, for every
  `c` there are coefficients `δ_1, …, δ_{t-1}` with `∑ δ_m x_j^m = c` for every `j ∈ J` (the
  polynomial `X · g`, `g` interpolating `c / x_j`). Adding `δ` to the coefficients therefore moves
  every share in `J` by `c`, which is how the shares of `α` and of `α'` get the same law.
-/

namespace Foundations

namespace Shamir

open Polynomial

/-! ### Linear combinations selected by bits -/

section Lin

variable {F : Type} [Field F]

/-- `lin cs w = ∑ w_i c_i`: the bits of `w` select constants of `cs` (both truncated to the shorter
length). -/
def lin : List F → List Bool → F
  | c :: cs, x :: w => (if x then c else 0) + lin cs w
  | _, _ => 0

@[simp] theorem lin_cons_cons (c : F) (cs : List F) (x : Bool) (w : List Bool) :
    lin (c :: cs) (x :: w) = (if x then c else 0) + lin cs w := rfl

@[simp] theorem lin_nil_left (w : List Bool) : lin ([] : List F) w = 0 := by
  cases w <;> rfl

@[simp] theorem lin_nil_right (cs : List F) : lin cs [] = 0 := by
  cases cs <;> rfl

theorem lin_append (cs cs' : List F) (w : List Bool) :
    lin (cs ++ cs') w = lin cs (w.take cs.length) + lin cs' (w.drop cs.length) := by
  induction cs generalizing w with
  | nil => simp
  | cons c cs ih =>
    cases w with
    | nil => simp
    | cons x w =>
      simp only [List.cons_append, lin_cons_cons, List.length_cons, List.take_succ_cons,
        List.drop_succ_cons, ih]
      ring

theorem lin_map_mul (cs : List F) (c : F) (w : List Bool) :
    lin (cs.map (· * c)) w = lin cs w * c := by
  induction cs generalizing w with
  | nil => simp
  | cons d cs ih =>
    cases w with
    | nil => simp
    | cons x w =>
      simp only [List.map_cons, lin_cons_cons, ih]
      split_ifs <;> ring

theorem lin_ofFn : ∀ {n : ℕ} (f : Fin n → F) (g : Fin n → Bool),
    lin (List.ofFn f) (List.ofFn g) = ∑ i, if g i then f i else 0
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, lin_cons_cons, lin_ofFn, Fin.sum_univ_succ]

end Lin

/-! ### Characteristic `2` -/

section CharTwo

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

theorem two_eq_zero_F : (2 : F) = 0 := by
  have h := map_ofNat (algebraMap (ZMod 2) F) 2
  rw [← h, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem add_self_F (c : F) : c + c = 0 := by
  rw [← two_mul, two_eq_zero_F, zero_mul]

theorem sub_eq_add_F (a b : F) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (add_self_F b)]

/-- `lin` turns XOR of selector words of the same length into addition. -/
theorem lin_xorWord (cs : List F) (w d : List Bool) (h : w.length = d.length) :
    lin cs (OTP.xorWord w d) = lin cs w + lin cs d := by
  induction cs generalizing w d with
  | nil => simp
  | cons c cs ih =>
    cases w with
    | nil =>
      cases d with
      | nil => simp [OTP.xorWord]
      | cons _ _ => simp at h
    | cons x w =>
      cases d with
      | nil => simp at h
      | cons y d =>
        simp only [OTP.xorWord_cons, List.headD_cons, List.tail_cons, lin_cons_cons]
        rw [ih w d (by simpa using h)]
        cases x <;> cases y <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte] <;>
          first | ring1 | linear_combination -add_self_F c

end CharTwo

/-! ### Coordinates in a `ZMod 2`-basis -/

section Bits

variable {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ} (B : Module.Basis (Fin k) (ZMod 2) F)

/-- The coordinate word of `x`: bit `b` is the `b`-th coordinate of `x` in `B`. -/
noncomputable def bits (x : F) : List Bool := List.ofFn fun b => decide (B.repr x b = 1)

/-- The element with the coordinate word `v` (missing bits read `0`). -/
noncomputable def ofBits (v : List Bool) : F := lin (List.ofFn fun b => B b) v

@[simp] theorem length_bits (x : F) : (bits B x).length = k := by simp [bits]

theorem zmod2_smul (r : ZMod 2) (v : F) : r • v = if decide (r = 1) then v else 0 := by
  have h : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases h r with rfl | rfl
  · simp
  · simp

theorem ofBits_ofFn (g : Fin k → Bool) :
    ofBits B (List.ofFn g) = B.equivFun.symm fun b => if g b then 1 else 0 := by
  rw [ofBits, lin_ofFn, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases g b <;> simp

theorem ofBits_bits (x : F) : ofBits B (bits B x) = x := by
  rw [bits, ofBits, lin_ofFn]
  conv_rhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [zmod2_smul]

theorem ofFn_getElem_eq {v : List Bool} (hv : v.length = k) :
    v = List.ofFn fun b : Fin k => v[(b : ℕ)]'(by omega) := by
  subst hv
  exact (List.ofFn_getElem).symm

theorem bits_ofBits (v : List Bool) (hv : v.length = k) : bits B (ofBits B v) = v := by
  conv_lhs => rw [ofFn_getElem_eq hv]
  rw [ofBits_ofFn, bits]
  conv_rhs => rw [ofFn_getElem_eq hv]
  congr 1
  funext b
  rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  cases v[(b : ℕ)] <;> simp

theorem bits_injective : Function.Injective (bits B) := fun x y h => by
  rw [← ofBits_bits B x, h, ofBits_bits]

theorem xorWord_ofFn : ∀ {n : ℕ} (f g : Fin n → Bool),
    OTP.xorWord (List.ofFn f) (List.ofFn g) = List.ofFn fun i => xor (f i) (g i)
  | 0, f, g => rfl
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, OTP.xorWord_cons, List.headD_cons, List.tail_cons,
      xorWord_ofFn, List.ofFn_succ]

theorem decide_add_zmod2 (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **`bits` turns addition into XOR.** -/
theorem bits_add (x y : F) : bits B (x + y) = OTP.xorWord (bits B x) (bits B y) := by
  rw [bits, bits, bits, xorWord_ofFn]
  congr 1
  funext b
  rw [map_add, Finsupp.add_apply, decide_add_zmod2]

theorem bits_zero : bits B (0 : F) = List.replicate k false := by
  simp [bits, List.ofFn_const]

/-- For every bit of `w` that is set, XOR the corresponding constant word into `acc`. -/
def cxorW : List Bool → List Bool → List (List Bool) → List Bool
  | acc, x :: w, c :: cs => cxorW (if x then OTP.xorWord acc c else acc) w cs
  | acc, _, _ => acc

@[simp] theorem cxorW_cons_cons (acc : List Bool) (x : Bool) (w : List Bool) (c : List Bool)
    (cs : List (List Bool)) : cxorW acc (x :: w) (c :: cs) =
      cxorW (if x then OTP.xorWord acc c else acc) w cs := rfl

@[simp] theorem cxorW_nil_left (acc : List Bool) (cs : List (List Bool)) : cxorW acc [] cs = acc := by
  cases cs <;> rfl

@[simp] theorem cxorW_nil_right (acc w : List Bool) : cxorW acc w [] = acc := by
  cases w <;> rfl

/-- **`cxorW` on bit encodings** computes `bits (a + lin cs w)`. -/
theorem cxorW_bits (cs : List F) (a : F) (w : List Bool) :
    cxorW (bits B a) w (cs.map (bits B)) = bits B (a + lin cs w) := by
  induction cs generalizing a w with
  | nil => simp
  | cons c cs ih =>
    cases w with
    | nil => simp
    | cons x w =>
      simp only [List.map_cons, cxorW_cons_cons, lin_cons_cons]
      cases x
      · simp [ih]
      · simp only [ite_true]
        rw [← bits_add, ih]
        congr 1
        ring

/-- The constant block of a multiplication by `c`: the words `B b · c`. -/
noncomputable def blockC (c : F) : List F := List.ofFn fun b => B b * c

@[simp] theorem length_blockC (c : F) : (blockC B c).length = k := by simp [blockC]

theorem lin_blockC (c : F) (v : List Bool) : lin (blockC B c) v = ofBits B v * c := by
  rw [blockC, ofBits, ← lin_map_mul, List.map_ofFn]
  rfl

/-- Multiplication by the constant `c` on words. -/
noncomputable def mulC (c : F) (v : List Bool) : List Bool :=
  cxorW (List.replicate k false) v ((blockC B c).map (bits B))

theorem mulC_eq (c : F) (v : List Bool) : mulC B c v = bits B (ofBits B v * c) := by
  rw [mulC, ← bits_zero B, cxorW_bits, lin_blockC, zero_add]

/-! ### Evaluation points -/

/-- The `k`-bit binary representation of `i`, least significant bit first. -/
def natBits (k i : ℕ) : List Bool := List.ofFn fun b : Fin k => i.testBit b

/-- The evaluation point of index `i`: the element with the coordinates `natBits k i`. -/
noncomputable def pt (i : ℕ) : F := ofBits B (natBits k i)

theorem bits_pt (i : ℕ) : bits B (pt B i) = natBits k i :=
  bits_ofBits B _ (by simp [natBits])

theorem pt_injOn {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) (h : pt B i = pt B j) : i = j := by
  have h' := congrArg (bits B) h
  rw [bits_pt, bits_pt, natBits, natBits] at h'
  have hf := List.ofFn_injective h'
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < k
  · exact congrFun hf ⟨b, hb⟩
  · rw [Nat.testBit_eq_false_of_lt (hi.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (hj.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem pt_zero : pt B 0 = (0 : F) := by
  have : natBits k 0 = bits B (0 : F) := by
    rw [bits_zero]; simp [natBits, List.ofFn_const]
  rw [pt, this, ofBits_bits]

theorem pt_ne_zero {i : ℕ} (hi0 : 0 < i) (hi : i < 2 ^ k) : pt B i ≠ (0 : F) := by
  intro h
  rw [← pt_zero B] at h
  have := pt_injOn B hi (Nat.two_pow_pos k) h
  omega

/-! ### Coefficients from coins -/

/-- `n` chunks of `k` bits. -/
def chunks (k : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, w => w.take k :: chunks k n (w.drop k)

@[simp] theorem length_chunks (k n : ℕ) (w : List Bool) : (chunks k n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

theorem chunks_flatten (vs : List (List Bool)) (hv : ∀ v ∈ vs, v.length = k) :
    chunks k vs.length vs.flatten = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv0 := hv v (by simp)
    simp only [List.length_cons, chunks, List.flatten_cons]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      ih fun u hu => hv u (by simp [hu])]

/-- `∑_m a_m x^(m + e)`. -/
def powSum : List F → F → ℕ → F
  | [], _, _ => 0
  | a :: as, x, e => a * x ^ e + powSum as x (e + 1)

/-- The constants of a share at the point `x`: blocks for `x^e, x^(e+1), …` (`n` blocks). -/
noncomputable def csG (x : F) : ℕ → ℕ → List F
  | 0, _ => []
  | n + 1, e => blockC B (x ^ e) ++ csG x n (e + 1)

@[simp] theorem length_csG (x : F) (n e : ℕ) : (csG B x n e).length = n * k := by
  induction n generalizing e with
  | zero => simp [csG]
  | succ n ih => simp [csG, ih]; ring

/-- **The share constants read the coin word as coefficients**:
`lin (csG x n e) w = ∑_m ofBits(w_m) x^(m + e)`, `w_m` the `m`-th chunk of `k` bits. -/
theorem lin_csG (x : F) (n e : ℕ) (w : List Bool) :
    lin (csG B x n e) w = powSum ((chunks k n w).map (ofBits B)) x e := by
  induction n generalizing e w with
  | zero => simp [csG, chunks, powSum]
  | succ n ih =>
    simp only [csG, chunks, List.map_cons, powSum]
    rw [lin_append, length_blockC, lin_blockC, ih]

end Bits

/-! ### Lagrange interpolation at `0` and the shift of the coefficients -/

section Lagrange

variable {F : Type} [Field F]

theorem powSum_ofFn : ∀ {n : ℕ} (h : Fin n → F) (x : F) (e : ℕ),
    powSum (List.ofFn h) x e = ∑ m : Fin n, h m * x ^ ((m : ℕ) + e)
  | 0, h, x, e => by simp [powSum]
  | n + 1, h, x, e => by
    rw [List.ofFn_succ, powSum, powSum_ofFn, Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.val_succ]
      ring_nf

/-- The polynomial `∑_m C a_m X^(m + e)`. -/
noncomputable def polyOf : List F → ℕ → F[X]
  | [], _ => 0
  | a :: as, e => C a * X ^ e + polyOf as (e + 1)

theorem eval_polyOf (a : List F) (x : F) (e : ℕ) : (polyOf a e).eval x = powSum a x e := by
  induction a generalizing e with
  | nil => simp [polyOf, powSum]
  | cons a as ih => simp [polyOf, powSum, ih]

theorem degree_polyOf_lt (a : List F) (e : ℕ) : (polyOf a e).degree < ((e + a.length : ℕ) : WithBot ℕ) := by
  induction a generalizing e with
  | nil =>
    simp only [polyOf, degree_zero]
    exact WithBot.bot_lt_coe _
  | cons a as ih =>
    simp only [polyOf, List.length_cons]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_C_mul_X_pow_le e a) ?_
      exact_mod_cast (show e < e + (as.length + 1) by omega)
    · have := ih (e + 1)
      refine lt_of_lt_of_le this ?_
      exact_mod_cast (show e + 1 + as.length ≤ e + (as.length + 1) by omega)

theorem powSum_zero (a : List F) (e : ℕ) (he : 0 < e) : powSum a 0 e = 0 := by
  induction a generalizing e with
  | nil => rfl
  | cons a as ih => simp [powSum, zero_pow (by omega : e ≠ 0), ih (e + 1) (by omega)]

/-- The Lagrange coefficient of index `j` at `0`: `∏_{i ∈ J ∖ {j}} (x_j - x_i)⁻¹ (-x_i)`. -/
noncomputable def lagr (p : ℕ → F) (J : Finset ℕ) (j : ℕ) : F :=
  ∏ i ∈ J.erase j, (p j - p i)⁻¹ * -p i

/-- **Lagrange interpolation at `0`** (correctness of Shamir's scheme): for `|J| = t` distinct
points and `t - 1` coefficients `a`, `∑_{j ∈ J} (α + ∑ a_m x_j^(m+1)) λ_j = α`. -/
theorem lagrange_combine (p : ℕ → F) (J : Finset ℕ) (hinj : Set.InjOn p J) (α : F) (a : List F)
    (ha : a.length + 1 = J.card) :
    ∑ j ∈ J, (α + powSum a (p j) 1) * lagr p J j = α := by
  classical
  set f : F[X] := C α + polyOf a 1 with hf
  have hdeg : f.degree < J.card := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt degree_C_le ?_
      rw [← ha]; exact_mod_cast (show 0 < a.length + 1 by omega)
    · have := degree_polyOf_lt a 1
      rw [← ha]
      refine lt_of_lt_of_le this ?_
      exact_mod_cast (show 1 + a.length ≤ a.length + 1 by omega)
  have h := Lagrange.eq_interpolate hinj hdeg
  have h0 := congrArg (Polynomial.eval 0) h
  have hf0 : f.eval 0 = α := by
    simp [hf, eval_polyOf, powSum_zero a 1 one_pos]
  rw [hf0, Lagrange.interpolate_apply, eval_finsetSum] at h0
  refine Eq.trans ?_ h0.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, hf, eval_add, eval_C, eval_polyOf, Lagrange.basis, eval_prod, lagr]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Lagrange.basisDivisor]

/-- **The shift of the coefficients** (privacy of Shamir's scheme): for `n` distinct nonzero points
`x_j`, `j ∈ J`, and every `c`, some `n` coefficients `δ` have `∑_m δ_m x_j^(m+1) = c` for every
`j ∈ J`. -/
theorem exists_shift (p : ℕ → F) (J : Finset ℕ) (hinj : Set.InjOn p J)
    (hnz : ∀ j ∈ J, p j ≠ 0) (c : F) (n : ℕ) (hn : J.card = n) :
    ∃ δ : List F, δ.length = n ∧ ∀ j ∈ J, powSum δ (p j) 1 = c := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    refine ⟨[], rfl, fun j hj => ?_⟩
    rw [Finset.card_eq_zero] at hn
    simp [hn] at hj
  set g : F[X] := Lagrange.interpolate J p (fun j => c / p j) with hg
  have hdeg : g.degree < n := hn ▸ Lagrange.degree_interpolate_lt _ hinj
  have hnat : g.natDegree < n := by
    by_cases hg0 : g = 0
    · rw [hg0, natDegree_zero]; exact hpos
    · exact (natDegree_lt_iff_degree_lt hg0).mpr hdeg
  refine ⟨List.ofFn fun m : Fin n => g.coeff m, by simp, fun j hj => ?_⟩
  rw [powSum_ofFn]
  have hev := eval_eq_sum_range' hnat (p j)
  rw [Lagrange.eval_interpolate_at_node _ hinj hj] at hev
  have : ∑ m : Fin n, g.coeff m * p j ^ ((m : ℕ) + 1) =
      p j * ∑ i ∈ Finset.range n, g.coeff i * p j ^ i := by
    rw [Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [this, ← hev, mul_div_cancel₀ _ (hnz j hj)]

end Lagrange

end Shamir

end Foundations
