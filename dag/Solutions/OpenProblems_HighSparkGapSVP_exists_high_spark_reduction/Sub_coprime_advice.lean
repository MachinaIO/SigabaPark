import Definitions.Def_HighSparkFormulaEncoding

open OpenProblems.HighSparkGapSVP
namespace OpenProblems.HighSparkAdvice

/-- Factorial spacing makes distinct affine encodings pairwise coprime. -/
private theorem coprime_codes (K M : ℕ) (hM : K.factorial ∣ M)
    (i j : ℕ) (hij : i < j) (hj : j ≤ K) :
    (1 + M * (i + 1)).Coprime (1 + M * (j + 1)) := by
  let x := 1 + M * (i + 1)
  have hm : x.Coprime M := by
    exact ((Nat.coprime_add_mul_left_right M 1 (i+1)).mpr (by simp)).symm
  have hd : (j-i) ∣ M := (Nat.dvd_factorial (by omega) (by omega)).trans hM
  have he : 1 + M * (j+1) = M * (j-i) + x := by
    dsimp [x]
    have : j-i+i=j := by omega
    calc
      1 + M * (j+1) = 1 + M * ((j-i+i)+1) := by rw [this]
      _ = _ := by ring
  rw [he, Nat.coprime_add_self_right]
  exact hm.mul_right (hm.coprime_dvd_right hd)

/-- Divisibility and coprimality yield opposite sides of the L1 gap. -/
private theorem lattice_pair {q X C : ℕ} (hq : q.Prime) (hx : 3 ≤ X)
    (hc : 12 ≤ C) (hsize : (2*(C/3+1)+1)*(X+C+1) < q) :
    let H := Matrix.of (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (X : ZMod q) else C)
    hasSparkGt H 1 ∧
    (X ∣ C → isGapSVPYes H (C/3+1)) ∧
    (X.Coprime C → isGapSVPNo H (2*(C/3+1))) := by
  let _ : Fact (Nat.Prime q) := ⟨hq⟩
  intro H
  have hbase : X+C+1 ≤ (2*(C/3+1)+1)*(X+C+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hxq : X < q := by omega
  have hcq : C < q := by omega
  have hx0 : (X : ZMod q) ≠ 0 := by
    intro e; exact (Nat.not_dvd_of_pos_of_lt (by omega) hxq) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hc0 : (C : ZMod q) ≠ 0 := by
    intro e; exact (Nat.not_dvd_of_pos_of_lt (by omega) hcq) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  constructor
  · intro v hv hker
    have he := hker 0
    simp [H, Fin.sum_univ_two] at he
    have hv0 : v 0 ≠ 0 := by
      intro h
      obtain ⟨i, hi⟩ := hv
      have h1 : v 1 = 0 := by simpa [h, hc0] using he
      fin_cases i <;> simp_all
    have hv1 : v 1 ≠ 0 := by
      intro h
      simp [h, hx0, hv0] at he
    have hn (i : Fin 2) : v i ≠ 0 := by fin_cases i <;> assumption
    simp [hammingWeightModQ, hn]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨![u, -1], ⟨1, by simp⟩, ?_, ?_⟩
    · intro j
      simp [H, Fin.sum_univ_two, hu, mul_comm]
    · simp [l1Norm, Fin.sum_univ_two]
      have h := Nat.mul_le_mul_right u hx
      omega
  · intro hcop w hw hker
    by_contra! hb
    have he := hker 0
    simp [H, Fin.sum_univ_two] at he
    simp [l1Norm, Fin.sum_univ_two] at hb
    let z : ℤ := w 0 * X + w 1 * C
    have hzcast : (z : ZMod q) = 0 := by simpa [z] using he
    have hd : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzcast
    have hbound : z.natAbs < q := by
      have t := Int.natAbs_add_le (w 0 * X) (w 1 * C)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at t
      have hmul := Nat.mul_le_mul_right (X+C+1) hb
      have hby := Nat.add_le_add
        (Nat.mul_le_mul_left (w 0).natAbs (show X ≤ X+C+1 by omega))
        (Nat.mul_le_mul_left (w 1).natAbs (show C ≤ X+C+1 by omega))
      rw [← Nat.add_mul] at hby
      exact lt_of_le_of_lt (t.trans (hby.trans (hmul.trans (Nat.mul_le_mul_right _ (by omega))))) hsize
    have hz : z = 0 := by
      have d : q ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt d hbound)
    have hdC : (C : ℤ) ∣ w 0 * X := ⟨-w 1, by dsimp [z] at hz; linarith⟩
    have hdA : C ∣ (w 0).natAbs * X := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdC
    have hdw : C ∣ (w 0).natAbs := hcop.symm.dvd_of_dvd_mul_right hdA
    have h0 : w 0 = 0 := by
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdw (by omega))
    have h1 : w 1 = 0 := by
      have hz' : w 1 * (C : ℤ) = 0 := by simpa [z, h0] using hz
      rcases mul_eq_zero.mp hz' with h | h
      · exact h
      · omega
    obtain ⟨i, hi⟩ := hw
    fin_cases i <;> simp_all

/-- Compile nonuniform divisibility advice into a two-row reduction. -/
theorem build {n c : ℕ} (_hn : 0 < n) (code : ThreeCNF n c → ℕ)
    (hinj : Function.Injective code) (hcirc : ∀ q M C : ℕ, ∃ S,
      S ≤ 64*(n+c+1)^4 ∧ isCircuitReduction S (fun φ =>
        Matrix.of (fun (i : Fin 2) (_ : Fin 1) =>
          if i = 0 then ((1 + M*(code φ + 1) : ℕ) : ZMod q) else (C : ZMod q)))) :
    ∃ (q N m τY τN k S : ℕ)
        (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
        Nat.Prime q ∧ 0 < m ∧ 2 * m ≤ N ∧ N ≤ 64 * (n+c+1)^2 ∧
        S ≤ 64*(n+c+1)^4 ∧ 0 < τY ∧ k < q ∧ 2*k ≥ m ∧ τN ≥ 2*τY ∧
        isCircuitReduction S red ∧ isHighSparkReduction τY τN k red := by
  classical
  let K := Finset.univ.sup code
  let M := 12 * K.factorial
  let X (φ : ThreeCNF n c) := 1 + M * (code φ + 1)
  let sat := Finset.univ.filter (fun φ : ThreeCNF n c => isSatCNF φ)
  let P := ∏ φ ∈ sat, X φ
  let C := M * P
  have hM : 12 ≤ M := by
    dsimp [M]; have := Nat.factorial_pos K; omega
  have hx (φ) : 3 ≤ X φ := by dsimp [X]; nlinarith
  have hP : 0 < P := Finset.prod_pos (fun φ _ => by have := hx φ; omega)
  have hc : 12 ≤ C := by dsimp [C]; nlinarith
  let B := Finset.univ.sup X
  obtain ⟨q, hqsz, hq⟩ := Nat.exists_infinite_primes ((2*(C/3+1)+1)*(B+C+1)+1)
  obtain ⟨S, hs, hcir⟩ := hcirc q M C
  refine ⟨q, 2, 1, C/3+1, 2*(C/3+1), 1, S, _, hq, by decide, by decide, ?_, hs,
    by omega, hq.one_lt, by decide, le_rfl, hcir, ?_⟩
  · have : 0 < (n+c+1)^2 := by positivity
    omega
  intro φ
  have hB : X φ ≤ B := Finset.le_sup (Finset.mem_univ φ)
  have hsize := Nat.mul_le_mul_left (2*(C/3+1)+1) (Nat.add_le_add_right (Nat.add_le_add_right hB C) 1)
  obtain ⟨hsp, hyes, hno⟩ := lattice_pair hq (hx φ) hc (lt_of_le_of_lt hsize (by omega))
  refine ⟨hsp, fun hy => hyes ?_, fun hnφ => hno ?_⟩
  · exact (Finset.dvd_prod_of_mem X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)).trans (Nat.dvd_mul_left P M)
  · apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_add_mul_left_right M 1 (code φ+1)).mpr (by simp)).symm
    · apply Nat.Coprime.prod_right
      intro ψ hψ
      have hne : code φ ≠ code ψ := by
        intro he; exact hnφ ((hinj he) ▸ (Finset.mem_filter.mp hψ).2)
      have hfac : K.factorial ∣ M := Nat.dvd_mul_left _ _
      have hK (a : ThreeCNF n c) : code a ≤ K := Finset.le_sup (Finset.mem_univ _)
      rcases lt_or_gt_of_ne hne with h | h
      · exact coprime_codes K M hfac _ _ h (hK ψ)
      · exact (coprime_codes K M hfac _ _ h (hK φ)).symm

end OpenProblems.HighSparkAdvice

theorem solution :
    ∀ (numVars numClauses : ℕ), 0 < numVars →
      ∃ (q N m τY τN k S : ℕ)
        (red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)),
        Nat.Prime q ∧
        0 < m ∧
        2 * m ≤ N ∧
        N ≤ 64 * (numVars + numClauses + 1) ^ 2 ∧
        S ≤ 64 * (numVars + numClauses + 1) ^ 4 ∧
        0 < τY ∧
        k < q ∧
        2 * k ≥ m ∧
        τN ≥ 2 * τY ∧
        isCircuitReduction S red ∧
        isHighSparkReduction τY τN k red := by
  intro n c hn
  obtain ⟨code, hi, hc⟩ := OpenProblems.HighSparkGapSVP.exists_formula_encoding n c
  exact OpenProblems.HighSparkAdvice.build hn code hi hc
