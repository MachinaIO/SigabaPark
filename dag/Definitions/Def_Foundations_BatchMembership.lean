import Definitions.Def_Foundations_Impl_MerkleTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Boneh–Shoup v0.6, Theorem 8.7, p. 322. A Boolean mask selects positions in
the existing complete binary hash tree. A maximal subtree disjoint from the
selection contributes its root digest once. The mask and the selected data
are public inputs to membership verification and are excluded from proof size. -/

namespace Foundations.BatchMembership

/-- The authentication data in depth-first, left-to-right order. -/
def witness (g : List Bool → List Bool) : ℕ → List (List Bool) → List Bool → List (List Bool)
  | 0, T, mask => if mask.count true = 0 then [MerkleTree.root g 0 T] else []
  | h+1, T, mask =>
    if mask.count true = 0 then [MerkleTree.root g (h+1) T] else
      witness g h (T.take (2^h)) (mask.take (2^h)) ++
      witness g h (T.drop (2^h)) (mask.drop (2^h))

theorem witness_empty (g : List Bool → List Bool) (h : ℕ) (T : List (List Bool))
    (mask : List Bool) (hz : mask.count true = 0) :
    witness g h T mask = [MerkleTree.root g h T] := by
  cases h <;> simp [witness, hz]

/-- The concavity estimate needed when both children contain selected leaves. -/
theorem split_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+b)*Real.log (a+b) ≤
      a*Real.log a + b*Real.log b + (a+b)*Real.log 2 := by
  have term (x : ℝ) (hx : 0 < x) :
      x * (Real.log (a+b) - (Real.log 2 + Real.log x)) ≤ (a+b)/2 - x := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (a+b)/(2*x) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hx.le
    convert hh' using 1
    field_simp
  linarith [term a ha, term b hb]

/-- Counting transmitted digests, scaled by the natural logarithm of two. -/
theorem length_scaled (g : List Bool → List Bool) (h : ℕ) (T : List (List Bool))
    (mask : List Bool) (hm : mask.length = 2^h) (hp : 0 < mask.count true) :
    ((witness g h T mask).length : ℝ) * Real.log 2 ≤
      (mask.count true : ℝ) * (h * Real.log 2 - Real.log (mask.count true)) := by
  induction h generalizing T mask with
  | zero =>
    have hc := List.count_le_length (a := true) (l := mask)
    have ho : mask.count true = 1 := by simp at hm; omega
    simp [witness, ho]
  | succ h ih =>
    let L := mask.take (2^h)
    let R := mask.drop (2^h)
    have hL : L.length = 2^h := by simp [L, hm, pow_succ, Nat.min_def]
    have hR : R.length = 2^h := by simp [R, hm, pow_succ]; omega
    have sumN : mask.count true = L.count true + R.count true := by
      rw [← List.count_append]; simp [L, R]
    have sumR : (mask.count true : ℝ) = (L.count true : ℝ) + (R.count true : ℝ) := by
      exact_mod_cast sumN
    rw [witness, if_neg (Nat.ne_of_gt hp), List.length_append, Nat.cast_add, Nat.cast_succ]
    change (( (witness g h _ L).length : ℝ) + ((witness g h _ R).length : ℝ)) * _ ≤ _
    have logpos := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    by_cases zl : L.count true = 0
    · have zr : 0 < R.count true := by omega
      have eq : mask.count true = R.count true := by omega
      have one : (1 : ℝ) ≤ R.count true := by exact_mod_cast zr
      rw [eq, witness_empty _ _ _ _ zl]
      simp only [List.length_singleton, Nat.cast_one]
      nlinarith [ih (T.drop (2^h)) R hR zr, mul_le_mul_of_nonneg_right one logpos.le]
    · have pl : 0 < L.count true := by omega
      by_cases zr : R.count true = 0
      · have eq : mask.count true = L.count true := by omega
        have one : (1 : ℝ) ≤ L.count true := by exact_mod_cast pl
        rw [eq, witness_empty _ _ _ _ zr]
        simp only [List.length_singleton, Nat.cast_one]
        nlinarith [ih (T.take (2^h)) L hL pl, mul_le_mul_of_nonneg_right one logpos.le]
      · have pr : 0 < R.count true := by omega
        rw [sumR]
        nlinarith [ih (T.take (2^h)) L hL pl, ih (T.drop (2^h)) R hR pr,
          split_entropy (a := (L.count true : ℝ)) (b := (R.count true : ℝ))
            (by exact_mod_cast pl) (by exact_mod_cast pr)]

/-- Read a witness from a digest stream. Only selected leaves of the data vector
are read. The second component of the result is the unused stream suffix. -/
def readWitness (g : List Bool → List Bool) :
    ℕ → List (List Bool) → List Bool → List (List Bool) →
      Option (List Bool × List (List Bool))
  | 0, T, mask, ds =>
    if mask.count true = 0 then ds.head?.map (fun d => (d, ds.tail))
    else some (g (T.getD 0 []), ds)
  | h+1, T, mask, ds =>
    if mask.count true = 0 then ds.head?.map (fun d => (d, ds.tail)) else do
      let (l, ds') ← readWitness g h (T.take (2^h)) (mask.take (2^h)) ds
      let (r, ds'') ← readWitness g h (T.drop (2^h)) (mask.drop (2^h)) ds'
      return (g (l ++ r), ds'')

theorem read_append (g : List Bool → List Bool) (h : ℕ) (T : List (List Bool))
    (mask : List Bool) (tail : List (List Bool)) :
    readWitness g h T mask (witness g h T mask ++ tail) =
      some (MerkleTree.root g h T, tail) := by
  induction h generalizing T mask tail with
  | zero => by_cases hz : mask.count true = 0 <;> simp [readWitness, witness, hz, MerkleTree.root]
  | succ h ih =>
    by_cases hz : mask.count true = 0
    · simp [readWitness, witness, hz]
    · simp [readWitness, witness, hz, List.append_assoc, ih, MerkleTree.root]

theorem payload_width (g : List Bool → List Bool) (a t : ℕ)
    (hf : ∀ w : List Bool, (w.length = a ∨ w.length = 2*t) → (g w).length = t)
    (h : ℕ) (T : List (List Bool)) (mask : List Bool)
    (ht : T.length = 2^h) (hx : ∀ x ∈ T, x.length = a) :
    (witness g h T mask).flatten.length = (witness g h T mask).length * t := by
  induction h generalizing T mask with
  | zero =>
    have hr := MerkleTree.length_root g a t hf 0 T ht hx
    by_cases hz : mask.count true = 0 <;> simp [witness, hz, hr]
  | succ h ih =>
    by_cases hz : mask.count true = 0
    · simp [witness, hz, MerkleTree.length_root g a t hf _ T ht hx]
    · have hl := ih (T.take (2^h)) (mask.take (2^h))
          (by rw [List.length_take, ht, pow_succ]; omega)
          (fun x hm => hx x (List.mem_of_mem_take hm))
      have hr := ih (T.drop (2^h)) (mask.drop (2^h))
          (by rw [List.length_drop, ht, pow_succ]; omega)
          (fun x hm => hx x (List.mem_of_mem_drop hm))
      simp [witness, hz, hl, hr, Nat.add_mul]

end Foundations.BatchMembership
