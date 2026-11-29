import Definitions.Def_Open_HighSparkGapSVP

namespace OpenProblems.HighSparkGapSVP

private abbrev Query (n c : ℕ) := Fin c × Fin 3 × (Fin n × Bool)

private def digit {n c : ℕ} (φ : ThreeCNF n c) (x : Query n c) : ℕ :=
  if φ x.1 x.2.1 = x.2.2 then 1 else 0

private def bits {n c : ℕ} (φ : ThreeCNF n c) : List (Query n c) → ℕ
  | [] => 0
  | x :: xs => 2 * bits φ xs + digit φ x

private theorem bits_ext {n c : ℕ} (φ ψ : ThreeCNF n c) (xs : List (Query n c))
    (h : bits φ xs = bits ψ xs) : ∀ x ∈ xs, digit φ x = digit ψ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [bits] at h
    have a : digit φ x ≤ 1 := by simp [digit]; split <;> decide
    have b : digit ψ x ≤ 1 := by simp [digit]; split <;> decide
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact ih (by omega) y hy

private theorem compileBits {n c q : ℕ} (xs : List (Query n c)) :
    ∃ (s : ℕ) (circ : ArithCircuit n c q s) (out : Fin s),
      s = 3 * xs.length + 1 ∧ ∀ φ, evalCircuit circ φ out = (bits φ xs : ZMod q) := by
  induction xs with
  | nil =>
    exact ⟨1, .snoc .empty (.const 0), Fin.last 0, rfl, by intro φ; simp only [evalCircuit, Fin.snoc_last, bits, Nat.cast_zero]⟩
  | cons x xs ih =>
    obtain ⟨s, circ, out, hs, hv⟩ := ih
    let dbl := circ.snoc (.add out out)
    let inp := dbl.snoc (.input x.1 x.2.1 x.2.2.1 x.2.2.2)
    let total := inp.snoc (.add (Fin.last s).castSucc (Fin.last (s+1)))
    refine ⟨s+3, total, Fin.last (s+2), by simp [hs]; omega, ?_⟩
    intro φ
    simp only [total, inp, dbl, evalCircuit, Fin.snoc_last, Fin.snoc_castSucc, bits,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hv]
    rcases x with ⟨i, j, v, b⟩
    simp [digit, cnfIndicator, two_mul]

/-- Every formula has an injective natural code for which the two prescribed
affine outputs are computed within the gate bound over any modulus. -/
theorem exists_formula_encoding (n c : ℕ) :
    ∃ code : ThreeCNF n c → ℕ, Function.Injective code ∧
      ∀ (q M C : ℕ), ∃ S, S ≤ 64 * (n + c + 1)^4 ∧
        isCircuitReduction S (fun φ => Matrix.of (fun (i : Fin 2) (_ : Fin 1) =>
          if i = 0 then ((1 + M*(code φ + 1) : ℕ) : ZMod q) else (C : ZMod q))) := by
  classical
  let xs := (Finset.univ : Finset (Query n c)).toList
  refine ⟨fun φ => bits φ xs, ?_, ?_⟩
  · intro φ ψ h
    funext i j
    let x : Query n c := (i, j, φ i j)
    have hx : x ∈ xs := by simp [xs]
    have he := bits_ext φ ψ xs h x hx
    simpa [x, digit, eq_comm] using he
  · intro q M C
    obtain ⟨s, circ, out, hs, hv⟩ := compileBits (q := q) xs
    let mWire := circ.snoc (.const (M : ZMod q))
    let product := mWire.snoc (.mul (Fin.last s) out.castSucc)
    let shift := product.snoc (.const ((1 + M : ℕ) : ZMod q))
    let affine := shift.snoc (.add (Fin.last (s+1)).castSucc (Fin.last (s+2)))
    let result := affine.snoc (.const (C : ZMod q))
    refine ⟨s + 5, ?_, result, (fun i _ => if i = 0 then (Fin.last (s+3)).castSucc
      else Fin.last (s+4)), ?_⟩
    · have hl : xs.length = c * (3 * (n * 2)) := by simp [xs, Query]
      rw [hs, hl]
      have hb : n * c ≤ (n+c+1)^2 := by nlinarith [sq_nonneg (n : ℤ), sq_nonneg (c : ℤ)]
      have hp : (n+c+1)^2 ≤ (n+c+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith [Nat.zero_le ((n+c+1)^4), Nat.one_le_pow 4 (n+c+1) (by omega)]
    · intro φ i j
      by_cases hi : i = 0
      · simp [Matrix.of_apply, hi, result, affine, shift, product, mWire, evalCircuit, hv]
        ring
      · simp [Matrix.of_apply, hi, result, evalCircuit]

end OpenProblems.HighSparkGapSVP
