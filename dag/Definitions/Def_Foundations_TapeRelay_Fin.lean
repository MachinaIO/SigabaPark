import Definitions.Def_Foundations_TapeRelay_Scan

/-!
# The tape relay: the law of the finisher

Composes the phases of the finisher of the tape relay (`Def_Foundations_TapeRelay`,
`Def_Foundations_TapeRelay_Scan`): from the configuration in which the simulation hands over
(the routed words `xp`, `xm`, `v` on `Xp`, `Xm`, `Vt` and the history `hdW h b`, `hmW h b` on
`Hd`, `Hm`, every head at the end of its word, the channel's buffer `b`), at least `finTime`
steps give the output and the oracle state of `finLaw`:

* the router rejects: output `[0]`;
* the query `xx = xp ++ xm` is one of the complete entries `h`: output `[0]`;
* otherwise: the flush (query the leftover buffer `b`, answer ignored), the query `xx`, and the
  output `[a = v]` for the answer `a`.

**`law_fin`**, with the clock `finTime T xB vB = (T + 1) (xB + 3) + 2 T + 4 xB + 3 vB + 20`
when `|hdW h b| ≤ T`, `|xx| ≤ xB`, `|v| ≤ vB`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.TRelay

open SigabaNeo Cslib Turing MultiTapeMachine

/-- The law of the finisher: the router's verdict `acc`, the query `xx`, the expected answer `v`,
the complete entries `h` of the history, the leftover buffer `b`. -/
noncomputable def finLaw {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (acc : Bool)
    (xx v : List Bool) (h : List (List Bool)) (b : List Bool) (s : σ) : PMF (List Bool × σ) :=
  if acc then
    (if xx ∈ h then PMF.pure ([false], s)
    else (O (0, b) s).bind fun r1 => (O (0, xx) r1.2).map fun r2 => ([decide (r2.1 = v)], r2.2))
  else PMF.pure ([false], s)

/-- The clock of the finisher. -/
def finTime (T xB vB : ℕ) : ℕ := (T + 1) * (xB + 3) + 2 * T + 4 * xB + 3 * vB + 20

section Fin

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  {M : MultiTapePTM kA Bool SA (Fin 1)} {T : ℕ} {w₀ : List Bool}
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- The output and the oracle state of a run. -/
abbrev outSt (r : Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x × σ) : List Bool × σ :=
  (r.1.tapes.output, r.2)

theorem ext_of_steps {c c' : Config (kA + 5 + 3) Bool (BS R kA SA T w₀) (Fin 1) x} {s : σ}
    {k B : ℕ} {G : PMF (List Bool × σ)}
    (hstep : ∀ n, lawB R M T w₀ O (k + n) c s = lawB R M T w₀ O n c' s)
    (hrest : ∀ n, B ≤ n → (lawB R M T w₀ O n c' s).map outSt = G) :
    ∀ n, k + B ≤ n → (lawB R M T w₀ O n c s).map outSt = G := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [hstep]
  exact hrest m (by omega)

theorem tVt_ne_tXp : tVt kA ≠ tXp kA := by simp [tVt, tXp, Fin.ext_iff]
theorem tVt_ne_tXm : tVt kA ≠ tXm kA := by simp [tVt, tXm, Fin.ext_iff]
theorem tVt_ne_tHd : tVt kA ≠ tHd kA := by simp [tVt, tHd, Fin.ext_iff]
theorem tVt_ne_tHm : tVt kA ≠ tHm kA := by simp [tVt, tHm, Fin.ext_iff]
theorem tXm_ne_tXp : tXm kA ≠ tXp kA := by simp [tXm, tXp, Fin.ext_iff]
theorem tXm_ne_tHd : tXm kA ≠ tHd kA := by simp [tXm, tHd, Fin.ext_iff]
theorem tXm_ne_tHm : tXm kA ≠ tHm kA := by simp [tXm, tHm, Fin.ext_iff]

theorem rwTapes_0 : rwTapes kA 0 = [tXm kA] := rfl
theorem rwTapes_1 : rwTapes kA 1 = [tXp kA] := rfl
theorem rwTapes_2 : rwTapes kA 2 = [tHd kA, tHm kA] := rfl
theorem rwTapes_5 : rwTapes kA 5 = [tVt kA] := rfl
theorem rwCond_0 : rwCond kA 0 = tXm kA := rfl
theorem rwCond_1 : rwCond kA 1 = tXp kA := rfl
theorem rwCond_2 : rwCond kA 2 = tHm kA := rfl
theorem rwCond_5 : rwCond kA 5 = tVt kA := rfl
theorem rwNext_0 : rwNext 0 = .inr 0 := rfl
theorem rwNext_1 : rwNext 1 = .inl (2, false) := rfl
theorem rwNext_2 : rwNext 2 = .inr 1 := rfl
theorem rwNext_5 : rwNext 5 = .inr 5 := rfl

variable (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)

/-- From the compare phase. -/
theorem fin_cmp (P : Fin (kA + 5 + 3) → ℤ) (s : σ) (a v : List Bool)
    (hVt : W (tVt kA) = tapeOfList v) :
    ∀ n, v.length + 2 ≤ n →
      (lawB R M T w₀ O n (fc (fS w₀ (.inr 5)) ip W (Function.update P (tVt kA) ((0 : ℕ) : ℤ))
        ⟨[], a, ((0 : ℕ) : ℤ)⟩ []) s).map outSt = PMF.pure ([decide (a = v)], s) := by
  obtain ⟨k, hk, hrun⟩ := law_cmp (R := R) (M := M) (T := T) (w₀ := w₀) O ip W P s a v hVt
    v.length 0 (by omega)
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + (m + 1) := ⟨n - k - 2, by omega⟩
  rw [hrun]
  simp only [List.drop_zero]
  have e := law_out (R := R) (M := M) (T := T) (w₀ := w₀) O (decide (a = v)) ip W
    (Function.update P (tVt kA) ((0 + k : ℕ) : ℤ)) ⟨[], a, ((0 + k : ℕ) : ℤ)⟩ s m
  by_cases hav : a = v
  · simp only [hav, decide_true, ite_true] at e ⊢; exact e
  · simp only [hav, decide_false, Bool.false_eq_true, ite_false] at e ⊢; exact e

/-- From the write phase (after the flush). -/
theorem fin_write (P : Fin (kA + 5 + 3) → ℤ) (s : σ) (xx v ans0 : List Bool)
    (hXp : W (tXp kA) = tapeOfList xx) (hVt : W (tVt kA) = tapeOfList v)
    (hPVt : P (tVt kA) = v.length) :
    ∀ n, xx.length + 1 + (v.length + 2) + (v.length + 2) ≤ n →
      (lawB R M T w₀ O n (fc (fS w₀ (.inr 4)) ip W (Function.update P (tXp kA) ((0 : ℕ) : ℤ))
        ⟨[], ans0, 0⟩ []) s).map outSt =
        (O (0, xx) s).map fun r2 => ([decide (r2.1 = v)], r2.2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = xx.length + 1 + m := ⟨n - xx.length - 1, by omega⟩
  have e := law_write (R := R) (M := M) (T := T) (w₀ := w₀) O ip W P ans0 0 s xx hXp xx.length 0
    (by omega) m
  simp only [List.take_zero] at e
  rw [e, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r2 => ?_)
  -- rewind `5`, then compare
  set P1 := Function.update P (tXp kA) (xx.length : ℤ) with hP1
  have hP1v : P1 (tVt kA) = v.length := by rw [hP1, Function.update_of_ne tVt_ne_tXp, hPVt]
  obtain ⟨m', rfl⟩ : ∃ m', m = v.length + 2 + m' := ⟨m - v.length - 2, by omega⟩
  have er := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (5 : Fin 6) ip W P1 ⟨[], r2.1, 0⟩ []
    r2.2 v.length v.length le_rfl (by rw [rwCond_5, hVt]; exact tapeOfList_eq_none_iff v)
    (by rw [rwTapes_5]; intro i hi; simp at hi; subst hi; exact hP1v) m'
  rw [er, rwTapes_5, rwNext_5]
  have hP2 : (fun j => if j ∈ [tVt kA] then (0 : ℤ) else P1 j) =
      Function.update P1 (tVt kA) ((0 : ℕ) : ℤ) := by
    funext j; by_cases hj : j = tVt kA
    · subst hj; simp
    · simp [hj, Function.update_of_ne hj]
  rw [hP2]
  exact fin_cmp O ip W P1 r2.2 r2.1 v hVt m' (by omega)

/-- From the flush. -/
theorem fin_flush (P : Fin (kA + 5 + 3) → ℤ) (s : σ) (xx v b ans0 : List Bool) (p0 : ℤ)
    (hXp : W (tXp kA) = tapeOfList xx) (hVt : W (tVt kA) = tapeOfList v)
    (hPVt : P (tVt kA) = v.length) :
    ∀ n, 1 + (xx.length + 1 + (v.length + 2) + (v.length + 2)) ≤ n →
      (lawB R M T w₀ O n (fc (fS w₀ (.inr 3)) ip W (Function.update P (tXp kA) ((0 : ℕ) : ℤ))
        ⟨b, ans0, p0⟩ []) s).map outSt =
        (O (0, b) s).bind fun r1 => (O (0, xx) r1.2).map fun r2 => ([decide (r2.1 = v)], r2.2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [law_fc_query O m _ (fS w₀ (.inr 4)) ip W _ _ [] s (fun bit => rfl), PMF.map_bind]
  refine congrArg _ (funext fun r1 => ?_)
  exact fin_write O ip W P r1.2 xx v r1.1 hXp hVt hPVt m (by omega)

/-- **The law of the finisher.** -/
theorem law_fin (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (s : σ) (u : R.Ou)
    (xp xm v : List Bool) (h : List (List Bool)) (b : List Bool)
    (hXp : W (tXp kA) = tapeOfList xp) (hPXp : P (tXp kA) = xp.length)
    (hXm : W (tXm kA) = tapeOfList xm) (hPXm : P (tXm kA) = xm.length)
    (hVt : W (tVt kA) = tapeOfList v) (hPVt : P (tVt kA) = v.length)
    (hHd : W (tHd kA) = tapeOfList (hdW h b)) (hHm : W (tHm kA) = tapeOfList (hmW h b))
    (hPHd : P (tHd kA) = (hdW h b).length) (hPHm : P (tHm kA) = (hdW h b).length)
    (hb : ch.queryBuffer = b) (T' xB vB : ℕ) (hT : (hdW h b).length ≤ T')
    (hB : R.acc u = true → (xp ++ xm).length ≤ xB ∧ v.length ≤ vB) :
    ∀ N, finTime T' xB vB ≤ N →
      (lawB R M T w₀ O N (fc (finOf w₀ u) ip W P ch []) s).map outSt =
        finLaw O (R.acc u) (xp ++ xm) v h b s := by
  intro N hN
  unfold finLaw
  by_cases hacc : R.acc u = true
  swap
  · -- rejected
    have hf : finOf (T := T) (kA := kA) (SA := SA) w₀ u = fS w₀ (.inr (if false then 7 else 6)) := by
      simp [finOf, hacc]
    rw [hf, if_neg hacc]
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by unfold finTime at hN; omega⟩
    have hb0 := law_out (R := R) (M := M) (T := T) (w₀ := w₀) O false ip W P ch s m
    have hch : ch = ⟨ch.queryBuffer, ch.answer, ch.answerPos⟩ := rfl
    exact hb0
  rw [if_pos hacc]
  obtain ⟨hxB, hvB⟩ := hB hacc
  have hf : finOf (T := T) (kA := kA) (SA := SA) w₀ u = fS w₀ (.inl (0, false)) := by
    simp [finOf, hacc]
  rw [hf]
  set xx := xp ++ xm with hxx
  set D := hdW h b
  set Mk := hmW h b
  have hMkD : Mk.length = D.length := length_hmW h b
  -- 1. rewind `Xm`
  set P1 := fun j => if j ∈ rwTapes kA 0 then (0 : ℤ) else P j with hP1
  have s1 : ∀ n, lawB R M T w₀ O (xm.length + 2 + n) (fc (fS w₀ (.inl (0, false))) ip W P ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inr 0)) ip W P1 ch []) s := by
    intro n
    have e := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (0 : Fin 6) ip W P ch [] s
      xm.length xm.length le_rfl (by rw [rwCond_0, hXm]; exact tapeOfList_eq_none_iff xm)
      (by rw [rwTapes_0]; intro i hi; simp at hi; subst hi; exact hPXm) n
    rw [e, rwNext_0]
  -- 2. copy
  set W2 := Function.update W (tXp kA) (tapeOfList xx) with hW2
  set P2 := Function.update (Function.update P1 (tXp kA) ((xp.length + xm.length : ℕ) : ℤ)) (tXm kA)
    (xm.length : ℤ) with hP2
  have s2 : ∀ n, lawB R M T w₀ O (xm.length + 1 + n) (fc (fS w₀ (.inr 0)) ip W P1 ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (1, false))) ip W2 P2 ch []) s := by
    intro n
    have e := law_copy (R := R) (M := M) (T := T) (w₀ := w₀) O ip W P1 ch s xp xm hXm xm.length 0
      (by omega) n
    have hW0 : Function.update W (tXp kA) (tapeOfList (xp ++ xm.take 0)) = W := by
      rw [List.take_zero, List.append_nil, ← hXp, Function.update_eq_self]
    have hP0 : Function.update (Function.update P1 (tXp kA) ((xp.length + 0 : ℕ) : ℤ)) (tXm kA)
        ((0 : ℕ) : ℤ) = P1 := by
      have h1 : P1 (tXp kA) = ((xp.length + 0 : ℕ) : ℤ) := by
        simp [hP1, rwTapes_0, (tXm_ne_tXp (kA := kA)).symm, hPXp]
      have h2 : P1 (tXm kA) = ((0 : ℕ) : ℤ) := by simp [hP1, rwTapes_0]
      rw [← h1, Function.update_eq_self, ← h2, Function.update_eq_self]
    rw [hW0, hP0] at e
    exact e
  -- 3. rewind `Xp`
  have hW2X : W2 (tXp kA) = tapeOfList xx := by simp [hW2]
  have hP2X : P2 (tXp kA) = xx.length := by
    simp [hP2, Function.update_of_ne (tXm_ne_tXp (kA := kA)).symm, hxx]
  set P3 := fun j => if j ∈ rwTapes kA 1 then (0 : ℤ) else P2 j with hP3
  have s3 : ∀ n, lawB R M T w₀ O (xx.length + 2 + n) (fc (fS w₀ (.inl (1, false))) ip W2 P2 ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (2, false))) ip W2 P3 ch []) s := by
    intro n
    have e := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (1 : Fin 6) ip W2 P2 ch [] s
      xx.length xx.length le_rfl (by rw [rwCond_1, hW2X]; exact tapeOfList_eq_none_iff xx)
      (by rw [rwTapes_1]; intro i hi; simp at hi; subst hi; exact hP2X) n
    rw [e, rwNext_1]
  -- 4. rewind `Hd`, `Hm`
  have hW2Hm : W2 (tHm kA) = tapeOfList Mk := by
    simp [hW2, Function.update_of_ne tXp_ne_tHm.symm, hHm]
  have hW2Hd : W2 (tHd kA) = tapeOfList D := by
    simp [hW2, Function.update_of_ne tXp_ne_tHd.symm, hHd]
  have hP3Hd : P3 (tHd kA) = D.length := by
    simp [hP3, rwTapes_1, tXp_ne_tHd.symm, hP2, Function.update_of_ne tXm_ne_tHd.symm,
      Function.update_of_ne tXp_ne_tHd.symm, hP1, rwTapes_0, tXm_ne_tHd.symm, hPHd]
  have hP3Hm : P3 (tHm kA) = D.length := by
    simp [hP3, rwTapes_1, tXp_ne_tHm.symm, hP2, Function.update_of_ne tXm_ne_tHm.symm,
      Function.update_of_ne tXp_ne_tHm.symm, hP1, rwTapes_0, tXm_ne_tHm.symm, hPHm]
  set P4 := fun j => if j ∈ rwTapes kA 2 then (0 : ℤ) else P3 j with hP4
  have s4 : ∀ n, lawB R M T w₀ O (D.length + 2 + n) (fc (fS w₀ (.inl (2, false))) ip W2 P3 ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inr 1)) ip W2 P4 ch []) s := by
    intro n
    have e := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (2 : Fin 6) ip W2 P3 ch [] s
      D.length D.length le_rfl
      (by rw [rwCond_2, hW2Hm, ← hMkD]; exact tapeOfList_eq_none_iff Mk)
      (by
        rw [rwTapes_2]; intro i hi; simp at hi
        rcases hi with hi | hi <;> subst hi
        · exact hP3Hd
        · exact hP3Hm) n
    rw [e, rwNext_2]
  have hP4e : pos3 P4 0 0 = P4 := by
    have h1 : P4 (tXp kA) = 0 := by
      simp [hP4, rwTapes_2, tXp_ne_tHd, tXp_ne_tHm, hP3, rwTapes_1]
    have h2 : P4 (tHd kA) = 0 := by simp [hP4, rwTapes_2]
    have h3 : P4 (tHm kA) = 0 := by simp [hP4, rwTapes_2]
    funext i
    by_cases i1 : i = tXp kA
    · subst i1; simp [pos3, h1]
    · by_cases i2 : i = tHm kA
      · subst i2; simp [pos3, Function.update_of_ne tXp_ne_tHm.symm, h3]
      · by_cases i3 : i = tHd kA
        · subst i3; simp [pos3, Function.update_of_ne tXp_ne_tHd.symm,
            Function.update_of_ne tHd_ne_tHm, h2]
        · simp [pos3, Function.update_of_ne i1, Function.update_of_ne i2, Function.update_of_ne i3]
  have hP4V : P4 (tVt kA) = v.length := by
    simp [hP4, rwTapes_2, tVt_ne_tHd, tVt_ne_tHm, hP3, rwTapes_1, tVt_ne_tXp, hP2, tVt_ne_tXm,
      Function.update_of_ne tVt_ne_tXm, Function.update_of_ne tVt_ne_tXp, hP1, rwTapes_0, hPVt]
  have hW2V : W2 (tVt kA) = tapeOfList v := by
    simp [hW2, Function.update_of_ne tVt_ne_tXp, hVt]
  -- 5. the scan
  have hsc := law_scan (R := R) (M := M) (T := T) (w₀ := w₀) O ip W2 P4 ch s xx D Mk hW2X hW2Hd
    hW2Hm b h [] [] rfl (by simp [D]) (by simp [Mk])
  simp only [List.length_nil, hP4e] at hsc
  have hhl : h.length ≤ D.length := by
    have : ∀ (h : List (List Bool)) (b : List Bool), h.length ≤ (hdW h b).length := by
      intro h b
      induction h with
      | nil => simp
      | cons e h ih => simp [hdW] at ih ⊢; omega
    exact this h b
  have hD : D.length ≤ T' := hT
  have hbound : xm.length + 2 + (xm.length + 1 + (xx.length + 2 + (D.length + 2 +
      (D.length + (h.length + 1) * (xx.length + 3))))) + (1 + (xx.length + 1 + (v.length + 2) +
      (v.length + 2))) ≤ finTime T' xB vB := by
    have hxm : xm.length ≤ xx.length := by simp [hxx]
    unfold finTime
    nlinarith
  by_cases hmem : xx ∈ h
  · rw [if_pos hmem]
    obtain ⟨k, hk, a', j', hrun⟩ := hsc.1 hmem
    have hall := ext_of_steps O s1 (ext_of_steps O s2 (ext_of_steps O s3 (ext_of_steps O s4
      (ext_of_steps O hrun (B := 1) (fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact law_out (R := R) (M := M) (T := T) (w₀ := w₀) O false ip W2 (pos3 P4 a' j') ch s m)))))
    exact hall N (by nlinarith)
  · rw [if_neg hmem]
    obtain ⟨k, hk, a', hrun⟩ := hsc.2 hmem
    have hpv : (Function.update (Function.update P4 (tHd kA) (a' : ℤ)) (tHm kA) (a' : ℤ))
        (tVt kA) = v.length := by
      rw [Function.update_of_ne tVt_ne_tHm, Function.update_of_ne tVt_ne_tHd, hP4V]
    have hall := ext_of_steps O s1 (ext_of_steps O s2 (ext_of_steps O s3 (ext_of_steps O s4
      (ext_of_steps O hrun (B := 1 + (xx.length + 1 + (v.length + 2) + (v.length + 2)))
        (fun n hn => by
          have hch : ch = ⟨b, ch.answer, ch.answerPos⟩ := by rw [← hb]
          rw [hch]
          exact fin_flush O ip W2 _ s xx v b ch.answer ch.answerPos hW2X hW2V hpv n hn)))))
    exact hall N (by nlinarith)

end Fin

end Foundations.TRelay
