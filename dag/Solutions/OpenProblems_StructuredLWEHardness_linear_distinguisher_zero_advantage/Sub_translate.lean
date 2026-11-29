import Definitions.Def_Open_StructuredLWEHardness

open OpenProblems.StructuredLWEHardness

theorem solution
    {q N m n : ℕ} [Fact (Nat.Prime q)]
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (w : Fin N → ZMod q) (col : Fin n) (B Be : ℕ)
    (hwH : ∃ j : Fin m, ∑ i : Fin N, w i * H i j ≠ 0) :
    structLWEAdv (Be := Be) H (linearDist w col B) = 0 := by
  classical
  let F (x : ZMod q) := boolToRat (isSmallMod q B x)
  let μ : ℚ := (∑ x, F x) / Fintype.card (ZMod q)
  have uniform {r : ℕ} (v : Fin r → ZMod q) (hv : ∃ i, v i ≠ 0) (d : ZMod q) :
      (∑ X : Matrix (Fin r) (Fin n) (ZMod q), F ((∑ i, v i * X i col) + d)) =
      Fintype.card (Matrix (Fin r) (Fin n) (ZMod q)) * μ := by
    obtain ⟨j, hj⟩ := hv
    let s (X : Matrix (Fin r) (Fin n) (ZMod q)) := (∑ i, v i * X i col) + d
    have htranslate (t : ZMod q) :
        (∑ X, F (s X + t)) = ∑ X, F (s X) := by
      let M : Matrix (Fin r) (Fin n) (ZMod q) := Matrix.of fun i _ => if i = j then t / v j else 0
      apply Fintype.sum_equiv (Equiv.addRight M)
      intro X
      change F (s X + t) = F (s (X + M))
      congr 1
      have hM : (∑ i, v i * M i col) = t := by
        simp [M, mul_ite]
        field_simp
      simp only [s, Matrix.add_apply, mul_add, Finset.sum_add_distrib, hM]
      abel
    have havg : (Fintype.card (ZMod q) : ℚ) * (∑ X, F (s X)) =
        Fintype.card (Matrix (Fin r) (Fin n) (ZMod q)) * (∑ t, F t) := by
      calc
        _ = ∑ t : ZMod q, ∑ X, F (s X + t) := by simp [htranslate]
        _ = ∑ X, ∑ t : ZMod q, F (s X + t) := Finset.sum_comm
        _ = ∑ _X : Matrix (Fin r) (Fin n) (ZMod q), ∑ t, F t := by
          apply Finset.sum_congr rfl
          intro X _
          exact Fintype.sum_equiv (Equiv.addLeft (s X)) _ _ (fun _ => rfl)
        _ = _ := by simp
    have hq : (Fintype.card (ZMod q) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change (∑ X, F (s X)) = _ * (_ / _)
    field_simp
    linarith
  let v (j : Fin m) := ∑ i : Fin N, w i * H i j
  have hw : ∃ i, w i ≠ 0 := by
    by_contra! hz
    obtain ⟨j, hj⟩ := hwH
    simp [hz] at hj
  have hu : unifAcceptProb (linearDist w col B) = μ := by
    have h := uniform w hw 0
    simp only [add_zero] at h
    unfold unifAcceptProb linearDist
    change (∑ X : Matrix (Fin N) (Fin n) (ZMod q), F (∑ i, w i * X i col)) / (Fintype.card (Matrix (Fin N) (Fin n) (ZMod q)) : ℚ) = μ
    rw [h, mul_div_cancel_left₀]
    exact_mod_cast Fintype.card_ne_zero
  have hr : realAcceptProb (Be := Be) H (linearDist w col B) = μ := by
    unfold realAcceptProb
    rw [Finset.sum_comm]
    let δ (E : Fin N → Fin n → smallErrorDomain Be) := ∑ i, w i * errorMatrix q N n Be E i col
    have hE (E : Fin N → Fin n → smallErrorDomain Be) :
        (∑ Z : Matrix (Fin m) (Fin n) (ZMod q), boolToRat (linearDist w col B (realSample H Z E))) =
          Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) * μ := by
      rw [← uniform v hwH (δ E)]
      apply Finset.sum_congr rfl
      intro Z _
      change F (∑ i, w i * ((H * Z) i col + errorMatrix q N n Be E i col)) = _
      congr 1
      simp only [mul_add, Finset.sum_add_distrib, δ, Matrix.mul_apply, Finset.mul_sum, v,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    simp_rw [hE]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hZ : (Fintype.card (Matrix (Fin m) (Fin n) (ZMod q)) : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hEpos : (Fintype.card (Fin N → Fin n → smallErrorDomain Be) : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
  simp [structLWEAdv, hr, hu]
