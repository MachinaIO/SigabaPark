import Definitions.Def_Foundations_TapeRelay

/-!
# The tape relay: the scan of the history

The scan phase of the tape relay (`Def_Foundations_TapeRelay`) compares the finisher's query
`xx` (on tape `Xp`) with every complete entry of the history, written on the tapes `Hd` (data)
and `Hm` (marks: `1` on data cells, `0` on the separator after each complete query, the leftover
buffer unterminated). In the *match* phase the heads of `Hd`, `Hm`, `Xp` move together while the
bits agree; on a mismatch the *skip* phase moves to the separator; at a separator with `Xp`
exhausted the query was found (output `0`); otherwise `Xp` is rewound (rewind `3`) and the next
entry is scanned. At the blank after the leftover buffer, `Xp` is rewound (rewind `4`) and the
flush starts.

* `law_skip`, `law_skipP`: the skip phase on an entry, on the leftover buffer;
* `law_matchF`, `law_matchE`, `law_matchP`: the match phase on an entry equal to the rest of
  `xx`, on one that is not, on the leftover buffer;
* **`law_scan`**: from the start of the history, if `xx` is one of the entries the output phase
  `0` is reached, otherwise the flush with `Xp` rewound, within
  `|hdW h b| + (|h| + 1) (|xx| + 3)` steps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.TRelay

open SigabaNeo Cslib Turing MultiTapeMachine

section Scan

variable {R : Router} {kA : ℕ} {SA : Type} [Fintype SA] [DecidableEq SA]
  {M : MultiTapePTM kA Bool SA (Fin 1)} {T : ℕ} {w₀ : List Bool}
  {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

theorem tHd_ne_tHm : tHd kA ≠ tHm kA := by simp [tHd, tHm, Fin.ext_iff]
theorem tXp_ne_tHd : tXp kA ≠ tHd kA := by simp [tXp, tHd, Fin.ext_iff]
theorem tXp_ne_tHm : tXp kA ≠ tHm kA := by simp [tXp, tHm, Fin.ext_iff]

/-- The heads `P` with those of `Hd` and `Hm` at `a` and that of `Xp` at `j`. -/
def pos3 (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) : Fin (kA + 5 + 3) → ℤ :=
  Function.update (Function.update (Function.update P (tHd kA) (a : ℤ)) (tHm kA) (a : ℤ))
    (tXp kA) (j : ℤ)

theorem pos3_hd (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) : pos3 P a j (tHd kA) = a := by
  simp [pos3, Function.update_of_ne tXp_ne_tHd.symm, Function.update_of_ne tHd_ne_tHm]

theorem pos3_hm (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) : pos3 P a j (tHm kA) = a := by
  simp [pos3, Function.update_of_ne tXp_ne_tHm.symm]

theorem pos3_xp (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) : pos3 P a j (tXp kA) = j := by
  simp [pos3]

theorem pos3_mv3 (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) :
    movP [tHd kA, tHm kA, tXp kA] ((1 : SignType) : ℤ) (pos3 P a j) = pos3 P (a + 1) (j + 1) := by
  funext i
  unfold movP
  by_cases h1 : i = tXp kA
  · subst h1; simp [pos3]
  · by_cases h2 : i = tHm kA
    · subst h2; simp [pos3, Function.update_of_ne tXp_ne_tHm.symm]
    · by_cases h3 : i = tHd kA
      · subst h3; simp [pos3, Function.update_of_ne tXp_ne_tHd.symm,
          Function.update_of_ne tHd_ne_tHm]
      · simp [pos3, h1, h2, h3, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]

theorem pos3_mv2 (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) :
    movP [tHd kA, tHm kA] ((1 : SignType) : ℤ) (pos3 P a j) = pos3 P (a + 1) j := by
  funext i
  unfold movP
  by_cases h1 : i = tXp kA
  · subst h1; simp [pos3, tXp_ne_tHd, tXp_ne_tHm]
  · by_cases h2 : i = tHm kA
    · subst h2; simp [pos3, Function.update_of_ne tXp_ne_tHm.symm]
    · by_cases h3 : i = tHd kA
      · subst h3; simp [pos3, Function.update_of_ne tXp_ne_tHd.symm,
          Function.update_of_ne tHd_ne_tHm]
      · simp [pos3, h1, h2, h3, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]

theorem pos3_rw (P : Fin (kA + 5 + 3) → ℤ) (a j : ℕ) :
    (fun i => if i ∈ [tXp kA] then (0 : ℤ) else pos3 P a j i) = pos3 P a 0 := by
  funext i
  by_cases h1 : i = tXp kA
  · subst h1; simp [pos3]
  · simp [pos3, h1, Function.update_of_ne h1]

theorem rwTapes_3 : rwTapes kA 3 = [tXp kA] := rfl
theorem rwTapes_4 : rwTapes kA 4 = [tXp kA] := rfl
theorem rwCond_3 : rwCond kA 3 = tXp kA := rfl
theorem rwCond_4 : rwCond kA 4 = tXp kA := rfl
theorem rwNext_3 : rwNext 3 = .inr 1 := rfl
theorem rwNext_4 : rwNext 4 = .inr 3 := rfl

variable (ip : Fin (x.length + 2)) (W : Fin (kA + 5 + 3) → ℤ → Option Bool)
  (P : Fin (kA + 5 + 3) → ℤ) (ch : Channel Bool) (s : σ) (xx D Mk : List Bool)
  (hX : W (tXp kA) = tapeOfList xx) (hD : W (tHd kA) = tapeOfList D)
  (hM : W (tHm kA) = tapeOfList Mk)

include hM in
theorem symM (a j : ℕ) : W (tHm kA) (pos3 P a j (tHm kA)) = Mk[a]? := by
  rw [pos3_hm, hM]; rfl

include hD in
theorem symD (a j : ℕ) : W (tHd kA) (pos3 P a j (tHd kA)) = D[a]? := by
  rw [pos3_hd, hD]; rfl

include hX in
theorem symX (a j : ℕ) : W (tXp kA) (pos3 P a j (tXp kA)) = xx[j]? := by
  rw [pos3_xp, hX]; rfl

include hM in
/-- **Skipping** the rest `e` of an entry to its separator, then rewind `3`. -/
theorem law_skip (j : ℕ) : ∀ (e : List Bool) (a : ℕ), (∀ t < e.length, Mk[a + t]? = some true) →
    Mk[a + e.length]? = some false → ∀ n,
    lawB R M T w₀ O (e.length + 1 + n) (fc (fS w₀ (.inr 2)) ip W (pos3 P a j) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (3, false))) ip W (pos3 P (a + e.length + 1) j) ch [])
        s := by
  intro e
  induction e with
  | nil =>
    intro a _ hsep n
    rw [show ([] : List Bool).length + 1 + n = n + 1 by simp; omega,
      law_fc_det O n _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1) none
        (some (fS w₀ (.inl (3, false))))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_2]; rw [symM W P Mk hM]; simp at hsep; simp [hsep])
        (fun _ => rfl), fc_step_mvs, pos3_mv2]
    simp [noSy, noMv]
  | cons d e ih =>
    intro a hm hsep n
    have h0 : Mk[a]? = some true := by simpa using hm 0 (by simp)
    rw [show (d :: e).length + 1 + n = (e.length + 1 + n) + 1 by simp; omega,
      law_fc_det O (e.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1) none
        (some (fS w₀ (.inr 2)))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_2]; rw [symM W P Mk hM, h0])
        (fun _ => rfl), fc_step_mvs, pos3_mv2]
    have e1 := ih (a + 1) (fun t ht => by
      have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
      (by simpa [show a + 1 + e.length = a + (e.length + 1) by omega] using hsep) n
    simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
    rw [e1]
    congr 3
    simp; omega

include hM in
/-- **Skipping** the leftover buffer `b` to the blank, then rewind `4`. -/
theorem law_skipP (j : ℕ) : ∀ (b : List Bool) (a : ℕ), (∀ t < b.length, Mk[a + t]? = some true) →
    Mk[a + b.length]? = none → ∀ n,
    lawB R M T w₀ O (b.length + 1 + n) (fc (fS w₀ (.inr 2)) ip W (pos3 P a j) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (4, false))) ip W (pos3 P (a + b.length) j) ch []) s := by
  intro b
  induction b with
  | nil =>
    intro a _ hend n
    rw [show ([] : List Bool).length + 1 + n = n + 1 by simp; omega,
      law_fc_det O n _ ip W _ ch [] s (a := mkA (noW kA) none
        (some (fS w₀ (.inl (4, false))))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_2]; rw [symM W P Mk hM]; simp at hend; simp [hend])
        (fun _ => rfl), fc_step_noW]
    simp
  | cons d b ih =>
    intro a hm hend n
    have h0 : Mk[a]? = some true := by simpa using hm 0 (by simp)
    rw [show (d :: b).length + 1 + n = (b.length + 1 + n) + 1 by simp; omega,
      law_fc_det O (b.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1) none
        (some (fS w₀ (.inr 2)))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_2]; rw [symM W P Mk hM, h0])
        (fun _ => rfl), fc_step_mvs, pos3_mv2]
    have e1 := ih (a + 1) (fun t ht => by
      have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
      (by simpa [show a + 1 + b.length = a + (b.length + 1) by omega] using hend) n
    simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
    rw [e1]
    congr 3
    simp; omega

include hX hD hM in
/-- **Matching** an entry `e` equal to the rest of `xx` (from `j`): the output phase `0`. -/
theorem law_matchF : ∀ (e : List Bool) (a j : ℕ), xx.drop j = e →
    (∀ t < e.length, D[a + t]? = some e[t]!) → (∀ t < e.length, Mk[a + t]? = some true) →
    Mk[a + e.length]? = some false → ∀ n,
    lawB R M T w₀ O (e.length + 1 + n) (fc (fS w₀ (.inr 1)) ip W (pos3 P a j) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inr 6)) ip W (pos3 P (a + e.length) (j + e.length)) ch [])
        s := by
  intro e
  induction e with
  | nil =>
    intro a j hxe _ _ hsep n
    have hxn : xx[j]? = none := by
      rw [List.getElem?_eq_none]; exact List.drop_eq_nil_iff.mp hxe
    rw [show ([] : List Bool).length + 1 + n = n + 1 by simp; omega,
      law_fc_det O n _ ip W _ ch [] s (a := mkA (noW kA) none
        (some (fS w₀ (.inr 6)))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_1]; rw [symM W P Mk hM, symX W P xx hX]
            simp at hsep; simp [hsep, hxn])
        (fun _ => rfl), fc_step_noW]
    simp
  | cons d e ih =>
    intro a j hxe hd hm hsep n
    have hj : j < xx.length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hxe; cases hxe
    have hxj : xx[j]? = some d := by
      have := congrArg (fun l => l[0]?) hxe; simpa using this
    have hm0 : Mk[a]? = some true := by simpa using hm 0 (by simp)
    have hd0 : D[a]? = some d := by simpa using hd 0 (by simp)
    rw [show (d :: e).length + 1 + n = (e.length + 1 + n) + 1 by simp; omega,
      law_fc_det O (e.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA, tXp kA] 1)
        none (some (fS w₀ (.inr 1)))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_1]
            rw [symM W P Mk hM, hm0, symX W P xx hX, symD W P D hD, hxj, hd0]; simp)
        (fun _ => rfl), fc_step_mvs, pos3_mv3]
    have hxe' : xx.drop (j + 1) = e := by
      have e1 := List.drop_eq_getElem_cons hj
      rw [e1] at hxe
      exact (List.cons.inj hxe).2
    have e1 := ih (a + 1) (j + 1) hxe'
      (fun t ht => by
        have := hd (t + 1) (by simp; omega)
        rw [show a + (t + 1) = a + 1 + t by omega] at this; simpa using this)
      (fun t ht => by
        have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
      (by simpa [show a + 1 + e.length = a + (e.length + 1) by omega] using hsep) n
    simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
    rw [e1]
    congr 3
    · simp; omega
    · simp; omega

include hX hD hM in
/-- **Matching** an entry `e` different from the rest of `xx` (from `j`): rewind `3` after its
separator, `Xp` at some `j' ≤ |xx|`. -/
theorem law_matchE : ∀ (e : List Bool) (a j : ℕ), j ≤ xx.length → xx.drop j ≠ e →
    (∀ t < e.length, D[a + t]? = some e[t]!) → (∀ t < e.length, Mk[a + t]? = some true) →
    Mk[a + e.length]? = some false → ∃ j' ≤ xx.length, ∀ n,
    lawB R M T w₀ O (e.length + 1 + n) (fc (fS w₀ (.inr 1)) ip W (pos3 P a j) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (3, false))) ip W (pos3 P (a + e.length + 1) j') ch [])
        s := by
  intro e
  induction e with
  | nil =>
    intro a j hj hxe _ _ hsep
    have hxn : xx[j]? ≠ none := by
      rw [Ne, List.getElem?_eq_none_iff]; intro h; exact hxe (List.drop_eq_nil_of_le h)
    refine ⟨j, hj, fun n => ?_⟩
    rw [show ([] : List Bool).length + 1 + n = n + 1 by simp; omega,
      law_fc_det O n _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1) none
        (some (fS w₀ (.inl (3, false))))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_1]; rw [symM W P Mk hM, symX W P xx hX]
            simp at hsep; simp [hsep, hxn])
        (fun _ => rfl), fc_step_mvs, pos3_mv2]
    simp [noSy, noMv]
  | cons d e ih =>
    intro a j hj hxe hd hm hsep
    have hm0 : Mk[a]? = some true := by simpa using hm 0 (by simp)
    have hd0 : D[a]? = some d := by simpa using hd 0 (by simp)
    by_cases hxj : xx[j]? = some d
    · have hjl : j < xx.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hxj; cases hxj
      have hxe' : xx.drop (j + 1) ≠ e := by
        intro h; apply hxe
        rw [List.drop_eq_getElem_cons hjl, h]
        rw [List.getElem?_eq_getElem hjl] at hxj
        rw [Option.some.inj hxj]
      obtain ⟨j', hj', hrun⟩ := ih (a + 1) (j + 1) (by omega) hxe'
        (fun t ht => by
          have := hd (t + 1) (by simp; omega)
          rw [show a + (t + 1) = a + 1 + t by omega] at this; simpa using this)
        (fun t ht => by
          have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
        (by simpa [show a + 1 + e.length = a + (e.length + 1) by omega] using hsep)
      refine ⟨j', hj', fun n => ?_⟩
      rw [show (d :: e).length + 1 + n = (e.length + 1 + n) + 1 by simp; omega,
        law_fc_det O (e.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA, tXp kA] 1)
          none (some (fS w₀ (.inr 1)))) (sy := noSy) (mv := noMv)
          (by simp only [trB, finTr, fS, opTr_1]
              rw [symM W P Mk hM, hm0, symX W P xx hX, symD W P D hD, hxj, hd0]; simp)
          (fun _ => rfl), fc_step_mvs, pos3_mv3]
      simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
      rw [hrun n]
      congr 3
      simp; omega
    · refine ⟨j, hj, fun n => ?_⟩
      rw [show (d :: e).length + 1 + n = (e.length + 1 + n) + 1 by simp; omega,
        law_fc_det O (e.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1)
          none (some (fS w₀ (.inr 2)))) (sy := noSy) (mv := noMv)
          (by simp only [trB, finTr, fS, opTr_1]
              rw [symM W P Mk hM, hm0, symX W P xx hX, symD W P D hD, hd0]; simp [hxj])
          (fun _ => rfl), fc_step_mvs, pos3_mv2]
      simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
      rw [law_skip O ip W P ch s Mk hM j e (a + 1)
        (fun t ht => by
          have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
        (by simpa [show a + 1 + e.length = a + (e.length + 1) by omega] using hsep) n]
      congr 3
      simp; omega

include hX hD hM in
/-- **Matching** the leftover buffer `b`: rewind `4` at its end, `Xp` at some `j' ≤ |xx|`. -/
theorem law_matchP : ∀ (b : List Bool) (a j : ℕ), j ≤ xx.length →
    (∀ t < b.length, D[a + t]? = some b[t]!) → (∀ t < b.length, Mk[a + t]? = some true) →
    Mk[a + b.length]? = none → ∃ j' ≤ xx.length, ∀ n,
    lawB R M T w₀ O (b.length + 1 + n) (fc (fS w₀ (.inr 1)) ip W (pos3 P a j) ch []) s =
      lawB R M T w₀ O n (fc (fS w₀ (.inl (4, false))) ip W (pos3 P (a + b.length) j') ch []) s := by
  intro b
  induction b with
  | nil =>
    intro a j hj _ _ hend
    refine ⟨j, hj, fun n => ?_⟩
    rw [show ([] : List Bool).length + 1 + n = n + 1 by simp; omega,
      law_fc_det O n _ ip W _ ch [] s (a := mkA (noW kA) none
        (some (fS w₀ (.inl (4, false))))) (sy := noSy) (mv := noMv)
        (by simp only [trB, finTr, fS, opTr_1]; rw [symM W P Mk hM]; simp at hend; simp [hend])
        (fun _ => rfl), fc_step_noW]
    simp
  | cons d b ih =>
    intro a j hj hd hm hend
    have hm0 : Mk[a]? = some true := by simpa using hm 0 (by simp)
    have hd0 : D[a]? = some d := by simpa using hd 0 (by simp)
    by_cases hxj : xx[j]? = some d
    · have hjl : j < xx.length := by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hxj; cases hxj
      obtain ⟨j', hj', hrun⟩ := ih (a + 1) (j + 1) (by omega)
        (fun t ht => by
          have := hd (t + 1) (by simp; omega)
          rw [show a + (t + 1) = a + 1 + t by omega] at this; simpa using this)
        (fun t ht => by
          have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
        (by simpa [show a + 1 + b.length = a + (b.length + 1) by omega] using hend)
      refine ⟨j', hj', fun n => ?_⟩
      rw [show (d :: b).length + 1 + n = (b.length + 1 + n) + 1 by simp; omega,
        law_fc_det O (b.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA, tXp kA] 1)
          none (some (fS w₀ (.inr 1)))) (sy := noSy) (mv := noMv)
          (by simp only [trB, finTr, fS, opTr_1]
              rw [symM W P Mk hM, hm0, symX W P xx hX, symD W P D hD, hxj, hd0]; simp)
          (fun _ => rfl), fc_step_mvs, pos3_mv3]
      simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
      rw [hrun n]
      congr 3
      simp; omega
    · refine ⟨j, hj, fun n => ?_⟩
      rw [show (d :: b).length + 1 + n = (b.length + 1 + n) + 1 by simp; omega,
        law_fc_det O (b.length + 1 + n) _ ip W _ ch [] s (a := mkA (mvs kA [tHd kA, tHm kA] 1)
          none (some (fS w₀ (.inr 2)))) (sy := noSy) (mv := noMv)
          (by simp only [trB, finTr, fS, opTr_1]
              rw [symM W P Mk hM, hm0, symX W P xx hX, symD W P D hD, hd0]; simp [hxj])
          (fun _ => rfl), fc_step_mvs, pos3_mv2]
      simp only [noSy, noMv, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
      rw [law_skipP O ip W P ch s Mk hM j b (a + 1)
        (fun t ht => by
          have := hm (t + 1) (by simp; omega); rwa [show a + (t + 1) = a + 1 + t by omega] at this)
        (by simpa [show a + 1 + b.length = a + (b.length + 1) by omega] using hend) n]
      congr 3
      simp; omega

theorem get_mid (pre e rest : List Bool) (t : ℕ) (ht : t < e.length) :
    (pre ++ (e ++ rest))[pre.length + t]? = some e[t]! := by
  rw [List.getElem?_append_right (by omega), show pre.length + t - pre.length = t by omega,
    List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  simp [ht]

theorem get_at (pre e rest : List Bool) :
    (pre ++ (e ++ rest))[pre.length + e.length]? = rest[0]? := by
  rw [List.getElem?_append_right (by omega), show pre.length + e.length - pre.length = e.length by
    omega, List.getElem?_append_right (by omega)]
  simp

include hX hD hM in
/-- **The scan of the history** from the start of the entries `h` (after the prefixes `pre`,
`preM`), followed by the leftover buffer `b`. -/
theorem law_scan (b : List Bool) : ∀ (h : List (List Bool)) (pre preM : List Bool),
    pre.length = preM.length → D = pre ++ hdW h b → Mk = preM ++ hmW h b →
    (xx ∈ h → ∃ k ≤ (hdW h b).length + (h.length + 1) * (xx.length + 3), ∃ a' j' : ℕ, ∀ n,
      lawB R M T w₀ O (k + n) (fc (fS w₀ (.inr 1)) ip W (pos3 P pre.length 0) ch []) s =
        lawB R M T w₀ O n (fc (fS w₀ (.inr 6)) ip W (pos3 P a' j') ch []) s) ∧
    (xx ∉ h → ∃ k ≤ (hdW h b).length + (h.length + 1) * (xx.length + 3), ∃ a' : ℕ, ∀ n,
      lawB R M T w₀ O (k + n) (fc (fS w₀ (.inr 1)) ip W (pos3 P pre.length 0) ch []) s =
        lawB R M T w₀ O n (fc (fS w₀ (.inr 3)) ip W (pos3 P a' 0) ch []) s) := by
  intro h
  induction h with
  | nil =>
    intro pre preM hl hDe hMe
    refine ⟨fun hmem => absurd hmem (by simp), fun _ => ?_⟩
    have hDb : D = pre ++ (b ++ []) := by simpa [hdW] using hDe
    have hMb : Mk = preM ++ (List.replicate b.length true ++ []) := by simpa [hmW] using hMe
    obtain ⟨j', hj', hrun⟩ := law_matchP (R := R) (M := M) (T := T) (w₀ := w₀) O ip W P ch s xx D Mk hX hD hM b pre.length 0 (by omega)
      (fun t ht => by rw [hDb]; exact get_mid pre b [] t ht)
      (fun t ht => by
        rw [hMb, hl]
        have := get_mid preM (List.replicate b.length true) [] t (by simpa using ht)
        simpa [List.getElem?_replicate, ht] using this)
      (by
        rw [hMb, hl]
        have := get_at preM (List.replicate b.length true) []
        simpa using this)
    refine ⟨b.length + 1 + (j' + 2), ?_, pre.length + b.length, fun n => ?_⟩
    · simp [hdW]; nlinarith
    · rw [show b.length + 1 + (j' + 2) + n = b.length + 1 + (j' + 2 + n) by omega, hrun]
      have e := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (4 : Fin 6) ip W
        (pos3 P (pre.length + b.length) j') ch [] s xx.length j' hj'
        (by rw [rwCond_4, hX]; exact tapeOfList_eq_none_iff xx)
        (by rw [rwTapes_4]; intro i hi; simp at hi; subst hi; exact pos3_xp _ _ _) n
      rw [e, rwTapes_4, rwNext_4, pos3_rw]
  | cons e h ih =>
    intro pre preM hl hDe hMe
    have hDe' : D = pre ++ (e ++ (false :: hdW h b)) := by rw [hDe]; simp [hdW]
    have hMe' : Mk = preM ++ (List.replicate e.length true ++ (false :: hmW h b)) := by
      rw [hMe]; simp [hmW]
    have hdat : ∀ t < e.length, D[pre.length + t]? = some e[t]! := fun t ht => by
      rw [hDe']; exact get_mid pre e _ t ht
    have hmk : ∀ t < e.length, Mk[pre.length + t]? = some true := fun t ht => by
      rw [hMe', hl]
      have := get_mid preM (List.replicate e.length true) (false :: hmW h b) t (by simpa using ht)
      simpa [List.getElem?_replicate, ht] using this
    have hsep : Mk[pre.length + e.length]? = some false := by
      rw [hMe', hl]
      have := get_at preM (List.replicate e.length true) (false :: hmW h b)
      simpa using this
    have hlen : (hdW (e :: h) b).length = e.length + 1 + (hdW h b).length := by
      simp [hdW]; omega
    have ih' := ih (pre ++ e ++ [false]) (preM ++ List.replicate e.length true ++ [false])
      (by simp [hl]) (by rw [hDe']; simp) (by rw [hMe']; simp)
    have hpl : (pre ++ e ++ [false]).length = pre.length + e.length + 1 := by simp; omega
    rw [hpl] at ih'
    by_cases hxe : xx = e
    · -- found at this entry
      subst hxe
      refine ⟨fun _ => ⟨xx.length + 1, by rw [hlen]; nlinarith, pre.length + xx.length,
        0 + xx.length, fun n => ?_⟩, fun hn => absurd (List.mem_cons_self) hn⟩
      exact law_matchF O ip W P ch s xx D Mk hX hD hM xx pre.length 0 (by simp) hdat hmk hsep n
    · -- a miss at this entry
      obtain ⟨j', hj', hrun⟩ := law_matchE (R := R) (M := M) (T := T) (w₀ := w₀) O ip W P ch s xx D Mk hX hD hM e pre.length 0
        (by omega) (by simpa using hxe) hdat hmk hsep
      have hrw : ∀ n, lawB R M T w₀ O (e.length + 1 + (j' + 2 + n))
          (fc (fS w₀ (.inr 1)) ip W (pos3 P pre.length 0) ch []) s =
          lawB R M T w₀ O n (fc (fS w₀ (.inr 1)) ip W (pos3 P (pre.length + e.length + 1) 0) ch [])
            s := by
        intro n
        rw [hrun]
        have e := law_rw (R := R) (M := M) (T := T) (w₀ := w₀) O (3 : Fin 6) ip W
          (pos3 P (pre.length + e.length + 1) j') ch [] s xx.length j' hj'
          (by rw [rwCond_3, hX]; exact tapeOfList_eq_none_iff xx)
          (by rw [rwTapes_3]; intro i hi; simp at hi; subst hi; exact pos3_xp _ _ _) n
        rw [e, rwTapes_3, rwNext_3, pos3_rw]
      constructor
      · intro hmem
        have hmem' : xx ∈ h := by
          rcases List.mem_cons.mp hmem with h1 | h1
          · exact absurd h1 hxe
          · exact h1
        obtain ⟨k, hk, a', j'', hk'⟩ := ih'.1 hmem'
        refine ⟨e.length + 1 + (j' + 2 + k), ?_, a', j'', fun n => ?_⟩
        · rw [hlen]; simp only [List.length_cons]; nlinarith
        · rw [show e.length + 1 + (j' + 2 + k) + n = e.length + 1 + (j' + 2 + (k + n)) by omega,
            hrw, hk']
      · intro hn
        have hn' : xx ∉ h := fun h1 => hn (List.mem_cons_of_mem _ h1)
        obtain ⟨k, hk, a', hk'⟩ := ih'.2 hn'
        refine ⟨e.length + 1 + (j' + 2 + k), ?_, a', fun n => ?_⟩
        · rw [hlen]; simp only [List.length_cons]; nlinarith
        · rw [show e.length + 1 + (j' + 2 + k) + n = e.length + 1 + (j' + 2 + (k + n)) by omega,
            hrw, hk']

end Scan

end Foundations.TRelay
