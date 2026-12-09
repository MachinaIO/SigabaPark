import Definitions.Def_Foundations_CW_RedFinal

/-! # Carter–Wegman signing layer on an explicit tape layout

The signing routine uses the tape count of an explicit no-op program for its
reserved machine block. The routine realizes the original signing oracle.
-/
namespace Foundations.CWR.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

open Foundations.Relay

noncomputable def layoutMachine : Machine := Prog.toMachineT (Prog.nop (0 : Fin 1)) 0 0 0
variable (pM : MAC.Params) (pF : PRF.Params)

def E0 (s : Fin (nT layoutMachine) → List Bool) : Prop := ∃ q, s = G layoutMachine q (lv [] [])
def E1 (s : Fin (nT layoutMachine) → List Bool) : Prop := ∃ q, s = G layoutMachine q (Y1 pM q)
def EQ (s : Fin (nT layoutMachine) → List Bool) : Prop :=
  ∃ q r, r.length = pF.inLen ∧ okM pM q = true ∧ s = G layoutMachine q (Y2 pM pF q r)
def E3 (s : Fin (nT layoutMachine) → List Bool) : Prop :=
  ∃ q r R, r.length = pF.inLen ∧ okM pM q = true ∧ R.length ≤ pF.outLen ∧
    s = G layoutMachine q (Y3 pM pF q r R)
def EZ (s : Fin (nT layoutMachine) → List Bool) : Prop :=
  ∃ q r, r.length = pF.inLen ∧ okM pM q = false ∧ s = G layoutMachine q (Y2 pM pF q r)

noncomputable def hT := takePhase (Op := Fin 1) (LcM pM) (eT layoutMachine)
noncomputable def hA := liftOps (ops' := 1) (viewPhase layoutMachine (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)))
noncomputable def hQ := queryPhase (0 : Fin 1) (eQ layoutMachine)
noncomputable def hC := liftOps (ops' := 1) (viewPhase layoutMachine (sC (Ns pM pF)))
noncomputable def hZ := liftOps (ops' := 1) (viewPhase layoutMachine (keepP [1, 2]))

/-- **The signing routine.** -/
noncomputable def sgMain :=
  ((hT pM).seq (hA pM pF)).seq (MultiTapePTM.branch (eW layoutMachine 29) ((hQ).seq (hC pM pF)) hZ)

theorem shT : SRuns (hT pM) (takeTime (LcM pM)) E0
    (fun s => pure (Function.update s (eT layoutMachine tOut) ((s (eT layoutMachine tIn)).take (LcM pM + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem shA : SRuns (hA pM pF) (Prog.timeBoundT (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM))
      (ℓs pM pF)) (E1 pM)
    (fun s => ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW layoutMachine i)))) :=
  ((srunsView layoutMachine _ (wf_sA _ _ _ _) (ℓs pM pF)).lift).mono le_rfl fun s ⟨q, hs⟩ => by
    subst hs; rw [G_comp]
    refine fits_upd (fits_lv (by simp) (by simp)) 39 ?_
    show _ ≤ 4 * Ns pM pF + 8
    rw [List.length_take]; unfold Ns; omega

/-- The query sent to the host: `r ++ C`. -/
noncomputable def Qs (s : Fin (nT layoutMachine) → List Bool) : List Bool := s (eW layoutMachine 3) ++ s (eW layoutMachine 39)

theorem shQ : SRuns hQ (queryTime (Ns pM pF) pF.outLen) (EQ pM pF)
    (fun s => (fun w => Function.update s (eQ layoutMachine tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qs s)) :=
  (srunsQuery (0 : Fin 1) (eQ layoutMachine) pF.outLen (Ns pM pF) Qs).mono le_rfl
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
    (fun s => ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
      Prog.denote (sC (Ns pM pF)) (fun i => s (eW layoutMachine i)))) :=
  ((srunsView layoutMachine _ (wf_of_lf _ (lf_sC _)) (ℓs pM pF)).lift).mono le_rfl
    fun s ⟨q, r, R, hr, _, hR, hs⟩ => by
      subst hs; rw [G_comp]
      have := len_Y2C pM q
      intro j
      simp only [Y3, Y2, vS, ℓs, Function.update_apply]
      split_ifs <;> (try simp [EtMM.flagW]) <;> (try split_ifs) <;> (try simp) <;> (unfold Ns; omega)

theorem shZ : SRuns hZ (Prog.timeBoundT (keepP [1, 2]) (ℓs pM pF)) (EZ pM pF)
    (fun s => ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
      Prog.denote (keepP [1, 2]) (fun i => s (eW layoutMachine i)))) :=
  ((srunsView layoutMachine _ (wf_of_lf _ (lf_keepP _)) (ℓs pM pF)).lift).mono le_rfl
    fun s ⟨q, r, hr, _, hs⟩ => by
      subst hs; rw [G_comp]
      have := len_Y2C pM q
      intro j
      simp only [Y2, vS, ℓs]
      split_ifs <;> (try simp [EtMM.flagW]) <;> (try split_ifs) <;> (try simp) <;> (unfold Ns; omega)

theorem thT {s a : Fin (nT layoutMachine) → List Bool} (hs : E0 s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT layoutMachine tOut)
      ((s (eT layoutMachine tIn)).take (LcM pM + 1)))) a) : E1 pM a := by
  obtain ⟨q, rfl⟩ := hs
  rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
  exact ⟨q, rfl⟩

theorem thA {s a : Fin (nT layoutMachine) → List Bool} (hs : E1 pM s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW layoutMachine i)))) a) :
    (a (eW layoutMachine 29) ≠ [] → EQ pM pF a) ∧ (a (eW layoutMachine 29) = [] → EZ pM pF a) := by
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

theorem thQ {s a : Fin (nT layoutMachine) → List Bool} (hs : EQ pM pF s)
    (ha : Supp ((fun w => Function.update s (eQ layoutMachine tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qs s)) a) : E3 pM pF a := by
  obtain ⟨q, r, hr, hq, rfl⟩ := hs
  obtain ⟨R, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, r, R.take pF.outLen, hr, hq, List.length_take_le _ _, rfl⟩

/-- The program of the signing routine. -/
noncomputable def Fsg (s : Fin (nT layoutMachine) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT layoutMachine) → List Bool) :=
  (pure (Function.update s (eT layoutMachine tOut) ((s (eT layoutMachine tIn)).take (LcM pM + 1))) >>=
    fun s => ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
      Prog.denote (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)) (fun i => s (eW layoutMachine i)))) >>= fun s' =>
    if s' (eW layoutMachine 29) = [] then
      ProbOracleComp.sample ((embedF (eW layoutMachine) s') <$>
        Prog.denote (keepP [1, 2]) (fun i => s' (eW layoutMachine i)))
    else ((fun w => Function.update s' (eQ layoutMachine tOut) (w.take pF.outLen)) <$>
        ProbOracleComp.query ((0 : Fin 1), Qs s')) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW layoutMachine) s) <$>
        Prog.denote (sC (Ns pM pF)) (fun i => s (eW layoutMachine i)))

theorem sruns_sgMain : SRuns (sgMain pM pF) (tsgMain pM pF) E0 (Fsg pM pF) := by
  have hY := (shQ pM pF).seq (shC pM pF) fun s hs a ha => thQ pM pF hs ha
  have hBr := SRuns.branch (eW layoutMachine 29) (hY.mono (t' := thY pM pF) (by unfold thY; omega)
      fun s h => h)
    ((shZ pM pF).mono (t' := thY pM pF) (by unfold thY; omega) fun s h => h)
  have hTA := (shT pM).seq (shA pM pF) fun s hs a ha => thT pM hs ha
  exact hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact thA pM pF (thT pM hs h1) h2

/-- **The joint oracle of the signing channel** (state `Unit` for the routine): `r ←R {0,1}^n`;
for a message `q`, query the host's evaluation channel with `r ++ q` and answer `r ++ v`; otherwise
answer the empty word. -/
theorem law_sgMain {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (q : List Bool) (u : τ) :
    ProbOracleComp.runWith O' (Fsg pM pF (G layoutMachine q (lv [] []))) u =
      (ojS pM pF O' q u).map fun r => (G layoutMachine q (lv r.1 []), r.2.2) := by
  unfold Fsg
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [eT_out, eT_in, G_zero, update_G, show Function.update (lv [] []) 39
    (q.take (LcM pM + 1)) = Y1 pM q from rfl, ProbOracleComp.runWith_sample, eval_view, law_Y1,
    PMF.map_comp, PMF.map_comp, PMF.bind_map, ojS, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  simp only [Function.comp_apply]
  rw [G_eW (Mc := layoutMachine) q _ 29, Y2_29]
  by_cases hq : okM pM q = true
  · rw [if_neg (by rw [hq]; simp [EtMM.flagW]), if_pos hq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_comp]
    have hQ : Qs (G layoutMachine q (Y2 pM pF q r)) = r ++ q := by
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

/-- The signing routine as a forwarding routine. -/
noncomputable def HfS : Fin 1 → FwdRoutine (42 + mTapes layoutMachine + 3) 1 := fun _ =>
  fwdF (sgMain pM pF) (tsgMain pM pF)

/-- **The inner layer.** -/
noncomputable def L1 (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfS pM pF) A [] (tsgMain pM pF) (LS pF)

theorem runWith_L1 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (A : Machine 1)
    (x : List Bool) (t : τ) :
    (L1 pM pF A).runWith O' x t = (A.runWith (OjS pM pF O') x ((), t)).map fun r => (r.1, r.2.2) := by
  unfold L1
  refine InlineFwd.runWith_fwdMachine (HfS pM pF) A [] _ _ O' (fun _ => []) (fun _ => True)
    (OjS pM pF O') (fun o => by simp [HfS, fwdF]) ?_ ?_ () trivial rfl x t
  · intro o b s _ _
    rw [layout_G (Mc := layoutMachine)]
    simp only [layout_G (Mc := layoutMachine)]
    have h := fwdRuns_of_sruns O' _ _ (sruns_sgMain pM pF) _ ⟨b, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (Fsg pM pF (G layoutMachine b (lv [] []))) u) =
        fun t => (OjS pM pF O' (o, b) (s, t)).map fun r => (G layoutMachine b (lv r.1 []), r.2.2) := by
      funext t
      rw [law_sgMain]
      rfl
    rw [e1] at h
    simpa [HfS] using h
  · intro o b s t _ _ r hr
    refine ⟨trivial, ?_⟩
    simp only [OjS, ojS, PMF.mem_support_bind_iff] at hr
    obtain ⟨rr, hrr, hr⟩ := hr
    have hl := BitString.length_of_mem_support_uniformList hrr
    split_ifs at hr
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      simp only [List.length_append, LS]
      have := List.length_take_le pF.outLen a.1
      omega
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

end Foundations.CWR.Tape
