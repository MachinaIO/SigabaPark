import Definitions.Def_Foundations_CW_RedEval

/-!
# The signing routine of the Carter–Wegman PRF adversary

Boneh–Shoup (v0.6), Theorem 7.9 (p. 270), the PRF adversary `B_F`: a signing query `m` of the MAC
adversary is answered with `(r, v)`, `r ←R {0,1}^n`. In the reduction of
`Def_Foundations_CW_RedFinal` the inner forwarding layer answers `A`'s signing queries by the
**signing routine** of this file: read the prefix `C` of `max msgLens + 1` bits of the query, check
that `C` is a message (`msgChk`), draw `r ←R {0,1}^n` (`coinsAt`), and if `C` is a message query
the host's evaluation channel with `r ++ C` and answer `r ++ v` (`v` the host's answer); otherwise
answer the empty word without querying.

The routine runs on the tapes of `Def_Foundations_EtM_RedCore` for a fixed machine `M0` whose
machine block is not used. `law_sgMain`: the routine realizes the joint oracle `ojS`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.CWR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

/-- The fixed machine whose tape layout the signing routine uses (its block is never run). -/
noncomputable def M0 : Machine := Glue.fixM 0 (fun _ => []) []

/-! ### Stage A -/

section SA

variable (N n lim : ℕ) (Ls : List ℕ)

/-- The coin-free start: the flag `29` (`|C|` a message length), the template `0^n` on `4`. -/
def sA1 : Prog 42 :=
  .prim (.copy 16 39) ⨾ msgChk Ls ⨾ .ifBit 28 (.prim (.snoc 29 true)) (Prog.nop 29) ⨾
    NumberKit.emitW 4 (List.replicate n false)

/-- The coin-free end: the query `frame (r ++ C) ++ 1^lim` on view `36`, `r` kept on view `3`. -/
def sA2 : Prog 42 :=
  .prim (.copy 7 3) ⨾ .prim (.copy 9 39) ⨾ NumberKit.moveN 7 9 N ⨾ frmN 36 7 N ⨾
    NumberKit.emitW 36 (List.replicate lim true) ⨾ keepP [1, 2, 3, 29, 36, 39]

/-- **Stage A of the signing routine.** -/
def sA : Prog 42 := sA1 n Ls ⨾ (coinsAt 3 4 5 6 ⨾ sA2 N lim)

/-- The view after stage A, with the coins `r`. -/
def vS (lim : ℕ) (lens : Finset ℕ) (C r : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 3 then r else if i = 29 then EtMM.flagW (decide (C.length ∈ lens))
    else if i = 36 then MultiTapeTM.frame (r ++ C) ++ List.replicate lim true
    else if i = 39 then C else []

theorem run_sA1 (lens : Finset ℕ) (C : List Bool) :
    let t := run (sA1 n (lens.sort (· ≤ ·))) (Function.update (lv [] []) 39 C)
    t 4 = List.replicate n false ∧ t 5 = [] ∧ t 6 = [] ∧ t 3 = [] ∧ t 7 = [] ∧ t 9 = [] ∧
      t 36 = [] ∧ t 1 = [] ∧ t 2 = [] ∧ t 39 = C ∧
      t 29 = EtMM.flagW (decide (C.length ∈ lens)) := by
  intro t
  set v₀ := Function.update (lv [] []) 39 C with hv₀
  have hu : run (.prim (.copy 16 39)) v₀ = Function.update v₀ 16 C := by
    simp [run_prim, Prim.apply, hv₀]
  obtain ⟨m28, m26, mother⟩ := run_msgChk (lens.sort (· ≤ ·)) (Function.update v₀ 16 C) false
    (by simp [hv₀, lv, Function.update_apply]) (by simp [hv₀, lv, Function.update_apply, EtMM.flagW])
  set s1 := run (msgChk (lens.sort (· ≤ ·))) (Function.update v₀ 16 C) with hs1
  have e28 : hd (s1 28) = decide (C.length ∈ lens) := by
    rw [m28]; simp only [EtMM.flagW, Bool.false_or, Function.update_self]
    split_ifs with h <;> simp_all [hd, Finset.mem_sort]
  have eo : ∀ j : Fin 42, j ≠ 25 → j ≠ 26 → j ≠ 27 → j ≠ 28 → j ≠ 16 → s1 j = v₀ j := by
    intro j a b c d f
    rw [mother j a b c d, Function.update_of_ne f]
  have ht : t = Function.update (run (.ifBit 28 (.prim (.snoc 29 true)) (Prog.nop 29)) s1) 4
      (run (.ifBit 28 (.prim (.snoc 29 true)) (Prog.nop 29)) s1 4 ++ List.replicate n false) := by
    simp only [t, sA1, run_seq, NumberKit.run_emitW]; rfl
  have e29 : s1 29 = [] := by
    rw [eo 29 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hv₀, lv]
  have hB : run (.ifBit 28 (.prim (.snoc 29 true)) (Prog.nop 29)) s1 =
      if decide (C.length ∈ lens) then Function.update s1 29 [true] else s1 := by
    rw [run_ifBit, e28]
    split_ifs <;> simp [run_prim, Prim.apply, e29, run_nop]
  have q : ∀ j : Fin 42, j ≠ 25 → j ≠ 26 → j ≠ 27 → j ≠ 28 → j ≠ 16 → j ≠ 29 → j ≠ 4 →
      t j = v₀ j := by
    intro j a b c d f g h
    rw [ht, Function.update_of_ne h, hB]
    split_ifs <;> simp [Function.update_of_ne g, eo j a b c d f]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, Function.update_self, hB]
    have : v₀ 4 = [] := by simp [hv₀, lv]
    split_ifs <;> simp [eo 4 (by decide) (by decide) (by decide) (by decide) (by decide), this]
  all_goals first
    | (rw [q _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
       simp [hv₀, lv])
    | (rw [ht, Function.update_of_ne (by decide), hB]
       split_ifs with hc <;> simp [EtMM.flagW, hc, e29])

theorem run_sA2 (t : Store 42) (C r : List Bool) (lens : Finset ℕ) (h1 : t 1 = []) (h2 : t 2 = [])
    (h7 : t 7 = []) (h9 : t 9 = []) (h36 : t 36 = []) (h39 : t 39 = C)
    (h29 : t 29 = EtMM.flagW (decide (C.length ∈ lens))) (hC : C.length ≤ N)
    (hrC : (r ++ C).length ≤ N) :
    run (sA2 N lim) (Function.update t 3 r) = vS lim lens C r := by
  simp only [sA2, run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (show (7 : Fin 42) ≠ 9 by decide)]
  rw [run_frmN (o := 36) (a := 7) (by decide) N _ (by
    simp [Function.update_apply, h7, h39, List.take_of_length_le hC]; rw [List.length_append] at hrC; omega)]
  rw [NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  simp only [vS]
  by_cases hi : i ∈ [1, 2, 3, 29, 36, 39]
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Function.update_apply, h1, h2, h7, h9, h36, h39, h29, List.take_of_length_le hC]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2]

theorem cf_sA1 : (sA1 n Ls).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_msgChk _) (cf_seq2 (cf_ifBit' (cf_prim' _) (cf_nop' _))
    (cf_emitW42 _ _)))

theorem cf_sA2 : (sA2 N lim).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (NumberKit.coinFree_moveN _ _ _) (cf_seq2
    (cf_frmN _ _ _) (cf_seq2 (cf_emitW42 _ _) (cf_keepP _)))))

theorem wf_sA : (sA N n lim Ls).WF :=
  ⟨wf_of_lf _ ⟨trivial, lf_msgChk _, ⟨trivial, lf_nop' _⟩, DHM.lf_emitW _ _⟩,
    wf_coinsAt 3 4 5 6 (by decide) (by decide),
    wf_of_lf _ ⟨trivial, trivial, lf_moveN _ _ _, lf_frmN _ _ _, DHM.lf_emitW _ _, lf_keepP _⟩⟩

/-- **The law of stage A**: `r ←R {0,1}^n`, then the view `vS C r`. -/
theorem law_sA (lens : Finset ℕ) (C : List Bool) (hC : C.length ≤ N) (hN : n + C.length ≤ N) :
    Prog.law (sA N n lim (lens.sort (· ≤ ·))) (Function.update (lv [] []) 39 C) =
      (uniformWord n).map fun r => vS lim lens C r := by
  obtain ⟨t4, t5, t6, -, t7, t9, t36, t1, t2, t39, t29⟩ := run_sA1 n lens C
  rw [sA, Prog.law_seq, law_cf _ (cf_sA1 _ _), PMF.pure_bind, Prog.law_seq,
    law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _ t5 t6, t4,
    List.length_replicate, PMF.bind_map, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hrl : r.length = n := BitString.length_of_mem_support_uniformList hr
  simp only [Function.comp_apply]
  rw [law_cf _ (cf_sA2 _ _),
    run_sA2 N lim _ C r lens t1 t2 t7 t9 t36 t39 t29 hC (by rw [List.length_append]; omega)]

end SA

/-! ### Stage C -/

/-- **Stage C**: the answer `r ++ R` (`r` on view `3`, `R` on view `37`). -/
def sC (N : ℕ) : Prog 42 := .prim (.copy 1 3) ⨾ NumberKit.moveN 1 37 N ⨾ keepP [1, 2]

theorem run_sC (N : ℕ) (v : Store 42) (r R : List Bool) (h2 : v 2 = []) (h3 : v 3 = r)
    (h37 : v 37 = R) (hR : R.length ≤ N) : run (sC N) v = lv (r ++ R) [] := by
  simp only [sC, run_seq, run_prim, Prim.apply]
  rw [NumberKit.run_moveN (show (1 : Fin 42) ≠ 37 by decide)]
  funext j
  rw [run_keepP]
  by_cases hj1 : j = 1
  · subst hj1; simp [lv, Function.update_apply, h3, h37, List.take_of_length_le hR]
  · by_cases hj2 : j = 2
    · subst hj2; simp [lv, h2]
    · simp [lv, hj1, hj2]

theorem lf_sC (N : ℕ) : (sC N).LoopFree := ⟨trivial, lf_moveN _ _ _, lf_keepP _⟩
theorem cf_sC (N : ℕ) : (sC N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (NumberKit.coinFree_moveN _ _ _) (cf_keepP _))

/-! ### The routine -/

section SParams

variable (pM : MAC.Params) (pF : PRF.Params)

/-- The prefix of the signing query that is read. -/
def LcM : ℕ := maxL pM.msgLens

/-- The bound of the words of the programs. -/
def Ns : ℕ := pF.inLen + LcM pM + pF.outLen + 3

/-- The bound of the view tapes. -/
def ℓs : Fin 42 → ℕ := fun _ => 4 * Ns pM pF + 8

/-- The sorted message lengths. -/
noncomputable def lsM : List ℕ := pM.msgLens.sort (· ≤ ·)

/-- The query is a message. -/
def okM (q : List Bool) : Bool := decide (q.length ∈ pM.msgLens)

theorem okM_take (q : List Bool) :
    decide ((q.take (LcM pM + 1)).length ∈ pM.msgLens) = okM pM q := by
  unfold okM
  by_cases hq : q.length ≤ LcM pM
  · rw [List.take_of_length_le (by omega)]
  · have h1 : (q.take (LcM pM + 1)).length = LcM pM + 1 := by rw [List.length_take]; omega
    rw [h1]
    have n1 : LcM pM + 1 ∉ pM.msgLens := fun h => by have := le_maxL _ h; unfold LcM at this; omega
    have n2 : q.length ∉ pM.msgLens := fun h => by have := le_maxL _ h; unfold LcM at hq; omega
    simp [n1, n2]

theorem okM_take' (q : List Bool) :
    decide (min (LcM pM + 1) q.length ∈ pM.msgLens) = okM pM q := by
  rw [← okM_take, List.length_take]

theorem take_okM (q : List Bool) (h : okM pM q = true) : q.take (LcM pM + 1) = q := by
  unfold okM at h
  have := le_maxL _ (of_decide_eq_true h)
  exact List.take_of_length_le (by unfold LcM; omega)

/-- The views. -/
def Y1 (q : List Bool) : Fin 42 → List Bool := Function.update (lv [] []) 39 (q.take (LcM pM + 1))
def Y2 (q r : List Bool) : Fin 42 → List Bool :=
  vS pF.outLen pM.msgLens (q.take (LcM pM + 1)) r
def Y3 (q r R : List Bool) : Fin 42 → List Bool := Function.update (Y2 pM pF q r) 37 R

def E0 (s : Fin (nT M0) → List Bool) : Prop := ∃ q, s = G M0 q (lv [] [])
def E1 (s : Fin (nT M0) → List Bool) : Prop := ∃ q, s = G M0 q (Y1 pM q)
def EQ (s : Fin (nT M0) → List Bool) : Prop :=
  ∃ q r, r.length = pF.inLen ∧ okM pM q = true ∧ s = G M0 q (Y2 pM pF q r)
def E3 (s : Fin (nT M0) → List Bool) : Prop :=
  ∃ q r R, r.length = pF.inLen ∧ okM pM q = true ∧ R.length ≤ pF.outLen ∧
    s = G M0 q (Y3 pM pF q r R)
def EZ (s : Fin (nT M0) → List Bool) : Prop :=
  ∃ q r, r.length = pF.inLen ∧ okM pM q = false ∧ s = G M0 q (Y2 pM pF q r)

theorem Y2_29 (q r : List Bool) : Y2 pM pF q r 29 = EtMM.flagW (okM pM q) := by
  simp [Y2, vS, okM_take']

noncomputable def hT := takePhase (Op := Fin 1) (LcM pM) (eT M0)
noncomputable def hA := liftOps (ops' := 1) (viewPhase M0 (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)))
noncomputable def hQ := queryPhase (0 : Fin 1) (eQ M0)
noncomputable def hC := liftOps (ops' := 1) (viewPhase M0 (sC (Ns pM pF)))
noncomputable def hZ := liftOps (ops' := 1) (viewPhase M0 (keepP [1, 2]))

/-- **The signing routine.** -/
noncomputable def sgMain :=
  ((hT pM).seq (hA pM pF)).seq (MultiTapePTM.branch (eW M0 29) ((hQ).seq (hC pM pF)) hZ)

theorem shT : SRuns (hT pM) (takeTime (LcM pM)) E0
    (fun s => pure (Function.update s (eT M0 tOut) ((s (eT M0 tIn)).take (LcM pM + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem shA : SRuns (hA pM pF) (Prog.timeBoundT (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM))
      (ℓs pM pF)) (E1 pM)
    (fun s => ProbOracleComp.sample ((embedF (eW M0) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW M0 i)))) :=
  ((srunsView M0 _ (wf_sA _ _ _ _) (ℓs pM pF)).lift).mono le_rfl fun s ⟨q, hs⟩ => by
    subst hs; rw [G_comp]
    refine fits_upd (fits_lv (by simp) (by simp)) 39 ?_
    show _ ≤ 4 * Ns pM pF + 8
    rw [List.length_take]; unfold Ns; omega

/-- The query sent to the host: `r ++ C`. -/
noncomputable def Qs (s : Fin (nT M0) → List Bool) : List Bool := s (eW M0 3) ++ s (eW M0 39)

theorem len_Y2C (q : List Bool) : (q.take (LcM pM + 1)).length ≤ LcM pM + 1 := by
  rw [List.length_take]; omega

theorem shQ : SRuns hQ (queryTime (Ns pM pF) pF.outLen) (EQ pM pF)
    (fun s => (fun w => Function.update s (eQ M0 tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qs s)) :=
  (srunsQuery (0 : Fin 1) (eQ M0) pF.outLen (Ns pM pF) Qs).mono le_rfl
    fun s ⟨q, r, hr, _, hs⟩ => by
      subst hs
      have := len_Y2C pM q
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, Qs, G_eW, G_eW]; simp [Y2, vS]
      · rw [Qs, G_eW, G_eW]; simp only [Y2, vS]; simp only [List.length_append]
        simp
        unfold Ns; omega
      · rw [eQ_out, G_eW]; simp [Y2, vS]
      · rw [eQ_2, G_eW]; simp [Y2, vS]

theorem shC : SRuns (hC pM pF) (Prog.timeBoundT (sC (Ns pM pF)) (ℓs pM pF)) (E3 pM pF)
    (fun s => ProbOracleComp.sample ((embedF (eW M0) s) <$>
      Prog.denote (sC (Ns pM pF)) (fun i => s (eW M0 i)))) :=
  ((srunsView M0 _ (wf_of_lf _ (lf_sC _)) (ℓs pM pF)).lift).mono le_rfl
    fun s ⟨q, r, R, hr, _, hR, hs⟩ => by
      subst hs; rw [G_comp]
      have := len_Y2C pM q
      intro j
      simp only [Y3, Y2, vS, ℓs, Function.update_apply]
      split_ifs <;> (try simp [EtMM.flagW]) <;> (try split_ifs) <;> (try simp) <;> (unfold Ns; omega)

theorem shZ : SRuns hZ (Prog.timeBoundT (keepP [1, 2]) (ℓs pM pF)) (EZ pM pF)
    (fun s => ProbOracleComp.sample ((embedF (eW M0) s) <$>
      Prog.denote (keepP [1, 2]) (fun i => s (eW M0 i)))) :=
  ((srunsView M0 _ (wf_of_lf _ (lf_keepP _)) (ℓs pM pF)).lift).mono le_rfl
    fun s ⟨q, r, hr, _, hs⟩ => by
      subst hs; rw [G_comp]
      have := len_Y2C pM q
      intro j
      simp only [Y2, vS, ℓs]
      split_ifs <;> (try simp [EtMM.flagW]) <;> (try split_ifs) <;> (try simp) <;> (unfold Ns; omega)

theorem law_Y1 (q : List Bool) :
    Prog.law (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (Y1 pM q) =
      (uniformWord pF.inLen).map fun r => Y2 pM pF q r := by
  have := len_Y2C pM q
  exact law_sA _ _ _ _ _ (by unfold Ns; omega) (by unfold Ns; omega)

theorem thT {s a : Fin (nT M0) → List Bool} (hs : E0 s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT M0 tOut)
      ((s (eT M0 tIn)).take (LcM pM + 1)))) a) : E1 pM a := by
  obtain ⟨q, rfl⟩ := hs
  rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
  exact ⟨q, rfl⟩

theorem thA {s a : Fin (nT M0) → List Bool} (hs : E1 pM s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW M0) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW M0 i)))) a) :
    (a (eW M0 29) ≠ [] → EQ pM pF a) ∧ (a (eW M0 29) = [] → EZ pM pF a) := by
  obtain ⟨q, rfl⟩ := hs
  have h := supp_sample ha
  rw [eval_view, law_Y1, PMF.map_comp, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hrl : r.length = pF.inLen := BitString.length_of_mem_support_uniformList hr
  simp only [Function.comp_apply, G_eW, Y2_29]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨q, r, hrl, ?_, rfl⟩
    by_contra hc; simp only [Bool.not_eq_true] at hc; rw [hc] at h; simp [EtMM.flagW] at h
  · refine ⟨q, r, hrl, ?_, rfl⟩
    by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hc] at h; simp [EtMM.flagW] at h

theorem thQ {s a : Fin (nT M0) → List Bool} (hs : EQ pM pF s)
    (ha : Supp ((fun w => Function.update s (eQ M0 tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qs s)) a) : E3 pM pF a := by
  obtain ⟨q, r, hr, hq, rfl⟩ := hs
  obtain ⟨R, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, r, R.take pF.outLen, hr, hq, List.length_take_le _ _, rfl⟩

/-- The clock of the branch. -/
noncomputable def thY : ℕ := queryTime (Ns pM pF) pF.outLen +
  Prog.timeBoundT (sC (Ns pM pF)) (ℓs pM pF) + Prog.timeBoundT (keepP [1, 2]) (ℓs pM pF)

/-- **The clock of the signing routine.** -/
noncomputable def tsgMain : ℕ := takeTime (LcM pM) +
  Prog.timeBoundT (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (ℓs pM pF) + (thY pM pF + 1)

/-- The program of the signing routine. -/
noncomputable def Fsg (s : Fin (nT M0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT M0) → List Bool) :=
  (pure (Function.update s (eT M0 tOut) ((s (eT M0 tIn)).take (LcM pM + 1))) >>=
    fun s => ProbOracleComp.sample ((embedF (eW M0) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW M0 i)))) >>= fun s' =>
    if s' (eW M0 29) = [] then
      ProbOracleComp.sample ((embedF (eW M0) s') <$>
        Prog.denote (keepP [1, 2]) (fun i => s' (eW M0 i)))
    else ((fun w => Function.update s' (eQ M0 tOut) (w.take pF.outLen)) <$>
        ProbOracleComp.query ((0 : Fin 1), Qs s')) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW M0) s) <$>
        Prog.denote (sC (Ns pM pF)) (fun i => s (eW M0 i)))

theorem sruns_sgMain : SRuns (sgMain pM pF) (tsgMain pM pF) E0 (Fsg pM pF) := by
  have hY := (shQ pM pF).seq (shC pM pF) fun s hs a ha => thQ pM pF hs ha
  have hBr := SRuns.branch (eW M0 29) (hY.mono (t' := thY pM pF) (by unfold thY; omega)
      fun s h => h)
    ((shZ pM pF).mono (t' := thY pM pF) (by unfold thY; omega) fun s h => h)
  have hTA := (shT pM).seq (shA pM pF) fun s hs a ha => thT pM hs ha
  exact hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact thA pM pF (thT pM hs h1) h2

/-- **The joint oracle of the signing channel** (state `Unit` for the routine): `r ←R {0,1}^n`;
for a message `q`, query the host's evaluation channel with `r ++ q` and answer `r ++ v`; otherwise
answer the empty word. -/
noncomputable def ojS {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (u : τ) : PMF (List Bool × (Unit × τ)) :=
  (uniformWord pF.inLen).bind fun r =>
    if okM pM q then (O' (0, r ++ q) u).map fun a => (r ++ a.1.take pF.outLen, ((), a.2))
    else PMF.pure ([], ((), u))

theorem law_sgMain {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (q : List Bool) (u : τ) :
    ProbOracleComp.runWith O' (Fsg pM pF (G M0 q (lv [] []))) u =
      (ojS pM pF O' q u).map fun r => (G M0 q (lv r.1 []), r.2.2) := by
  unfold Fsg
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [eT_out, eT_in, G_zero, update_G, show Function.update (lv [] []) 39
    (q.take (LcM pM + 1)) = Y1 pM q from rfl, ProbOracleComp.runWith_sample, eval_view, law_Y1,
    PMF.map_comp, PMF.map_comp, PMF.bind_map, ojS, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  simp only [Function.comp_apply]
  rw [G_eW (Mc := M0) q _ 29, Y2_29]
  by_cases hq : okM pM q = true
  · rw [if_neg (by rw [hq]; simp [EtMM.flagW]), if_pos hq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_comp]
    have hQ : Qs (G M0 q (Y2 pM pF q r)) = r ++ q := by
      simp [Qs, Y2, vS, take_okM pM q hq]
    rw [hQ, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    rw [eQ_out, update_G, eval_viewCF _ (cf_sC _),
      run_sC _ _ r (a.1.take pF.outLen) (by simp [Y2, vS]) (by simp [Y2, vS]) (by simp)
        (by have := List.length_take_le pF.outLen a.1; unfold Ns; omega), PMF.pure_map]
  · have hq' : okM pM q = false := by simpa using hq
    have hk : run (keepP [1, 2]) (Y2 pM pF q r) = lv [] [] := by
      funext i
      rw [run_keepP]
      by_cases h1 : i = 1
      · subst h1; simp [Y2, vS, lv]
      · by_cases h2 : i = 2
        · subst h2; simp [Y2, vS, lv]
        · simp [lv, h1, h2]
    rw [if_pos (by rw [hq']; simp [EtMM.flagW]), if_neg hq, ProbOracleComp.runWith_sample,
      eval_viewCF _ (cf_keepP _), PMF.pure_map, hk]
    simp

end SParams

end Foundations.CWR
