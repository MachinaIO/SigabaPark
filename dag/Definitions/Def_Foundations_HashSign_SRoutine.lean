import Definitions.Def_Foundations_SchnorrIDC_SimFwd

/-!
# Hash-and-sign (Theorem 13.1): a generic forwarding routine for the signature adversary `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The handler routines of the signature
adversary `B_S` (`Def_Foundations_HashSign_SOracle`) run one of two closed machines (the hash
algorithm `H` or the system-parameter generator `P`), so they are built on the layout of
`Def_Foundations_EtM_RedCore` for a **padding machine** `Mc = padM k` (only its number of tapes
`k` matters; `k = H.tapes + P.tapes` in the application), with the machine block of any machine
`M` with `M.tapes ≤ k` placed by the embedding `ePad Mc M` (view `40` its input, view `41` its
output, its other tapes above the view).

## The routine (`gR Mc M h L lim P1 P2 P3 B Bq`)

On the store `G b (lv [] st)` (query `b`, state `st`):

1. the prefix phase: view `39 := take (L + 1) b` (`v0 L b st`);
2. the coin-free loop-free view program `P1`;
3. the machine `M` on view `40`, output `W` on view `41`;
4. the coin-free loop-free view program `P2`;
5. if view `29` is blank, nothing; otherwise the query `unframe (view 36)` to the host's channel
   `0` (view `36 = frame q ++ 1^lim`), its answer cut to `lim` bits on view `37`, then the
   program `P3`.

**`fwdRuns_gR`**: on the pairs `(b, st)` of a predicate `Gd` for which the hypotheses `GHyp`
hold (bounds of the views, the blank tapes the phases need, the shape of the query), the routine
realizes `gLaw`:
`W ← M.run (v1 40); if v3 29 = [] then (G b v3) else r ← O' (0, unframe (v3 36)); G b (P3 …)`
with `v1 = P1 (v0 L b st)`, `v3 = P2 (v1[41 := W])`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR

/-! ### The padding machine and the embedding of a machine block -/

/-- A closed machine with `k` tapes that halts at once (only its number of tapes is used). -/
def padPTM (k : ℕ) : MultiTapePTM k Bool (Fin 1) (Fin 0) where
  initial := 0
  tr _ _ _ _ := fun _ => .step ⟨0, fun _ => (none, 0), none, none⟩ (fun o => o.elim0)
    (fun o => o.elim0)

/-- **The padding machine** with `k` tapes. -/
def padM (k : ℕ) : Machine := ⟨k, 1, padPTM k, 0⟩

section Pad

variable (Mc M : Machine) (h : M.tapes ≤ Mc.tapes)

/-- The position of tape `j` of the machine block of `M`. -/
def ePadF (j : Fin (mTapes M)) : Fin (nT Mc) :=
  if j = inW M then eW Mc 40 else if j = outW M then eW Mc 41
  else ⟨45 + j.val, by have := j.isLt; unfold nT mTapes at *; omega⟩

theorem ePadF_val (j : Fin (mTapes M)) : (ePadF Mc M h j).val =
    if j = inW M then 43 else if j = outW M then 44 else 45 + j.val := by
  unfold ePadF
  split_ifs <;> simp [eW_val]

theorem ePadF_inj : Function.Injective (ePadF Mc M h) := by
  intro a b hab
  have h' := congrArg Fin.val hab
  rw [ePadF_val, ePadF_val] at h'
  have hio := inW_ne_outW M
  split_ifs at h' <;>
    first | omega | (subst_vars; rfl) | exact Fin.ext (by omega)

/-- **The machine block of `M`** in the layout of `Mc`. -/
def ePad : Fin (mTapes M) ↪ Fin (nT Mc) := ⟨ePadF Mc M h, ePadF_inj Mc M h⟩

theorem ePad_inW : ePad Mc M h (inW M) = eW Mc 40 := by
  show ePadF Mc M h (inW M) = _
  unfold ePadF; rw [if_pos rfl]

theorem ePad_outW : ePad Mc M h (outW M) = eW Mc 41 := by
  show ePadF Mc M h (outW M) = _
  unfold ePadF; rw [if_neg (inW_ne_outW M).symm, if_pos rfl]

theorem ePad_other (j : Fin (mTapes M)) (h1 : j ≠ inW M) (h2 : j ≠ outW M) :
    (ePad Mc M h j).val = 45 + j.val := by
  show (ePadF Mc M h j).val = _
  rw [ePadF_val, if_neg h1, if_neg h2]

end Pad

/-! ### The routine -/

section Routine

variable (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L lim : ℕ) (P1 P2 P3 : Prog 42) (B Bq : ℕ)

noncomputable def gT := takePhase (Op := Fin 1) L (eT Mc)
noncomputable def gA := liftOps (ops' := 1) (viewPhase Mc P1)
noncomputable def gM := liftOps (ops' := 1) (machPhase M (ePad Mc M h))
noncomputable def gC := liftOps (ops' := 1) (viewPhase Mc P2)
noncomputable def gQ := queryPhase (0 : Fin 1) (eQ Mc)
noncomputable def gD := liftOps (ops' := 1) (viewPhase Mc P3)
noncomputable def gZ := liftOps (ops' := 1) (viewPhase Mc (Prog.nop 2))

/-- The routine's machine. -/
noncomputable def gMain :=
  (gT Mc L).seq ((gA Mc P1).seq ((gM Mc M h).seq ((gC Mc P2).seq
    (MultiTapePTM.branch (eW Mc 29) ((gQ Mc).seq (gD Mc P3)) (gZ Mc)))))

/-- The time of the branch. -/
noncomputable def gBr : ℕ :=
  queryTime Bq lim + Prog.timeBoundT P3 (ℓB B) + Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B)

/-- Its clock. -/
noncomputable def gTime : ℕ :=
  takeTime L + (Prog.timeBoundT P1 (ℓB B) + (machTime M + (Prog.timeBoundT P2 (ℓB B) +
    (gBr lim P3 B Bq + 1))))

/-- **The generic routine.** -/
noncomputable def gR : Relay.FwdRoutine (nT Mc) 1 :=
  fwdF (gMain Mc M h L P1 P2 P3) (gTime M L lim P1 P2 P3 B Bq)

end Routine

/-! ### The law -/

section Law

/-- The view after the prefix phase. -/
abbrev v0 (L : ℕ) (b st : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] st) 39 (b.take (L + 1))

/-- The view after the program `P1`. -/
abbrev v1 (L : ℕ) (P1 : Prog 42) (b st : List Bool) : Fin 42 → List Bool := run P1 (v0 L b st)

/-- The view after the program `P2`, for the machine's output `W`. -/
abbrev v3 (L : ℕ) (P1 P2 : Prog 42) (b st W : List Bool) : Fin 42 → List Bool :=
  run P2 (Function.update (v1 L P1 b st) 41 W)

/-- **The hypotheses of the generic routine** on the good pairs `(b, st)`. -/
structure GHyp (M : Machine) (L lim B Bq : ℕ) (P1 P2 P3 : Prog 42)
    (Gd : List Bool → List Bool → Prop) : Prop where
  lf1 : P1.LoopFree
  cf1 : P1.CoinFree
  lf2 : P2.LoopFree
  cf2 : P2.CoinFree
  lf3 : P3.LoopFree
  cf3 : P3.CoinFree
  hB : L + 1 + lim + M.time ≤ B
  st_le : ∀ b st, Gd b st → st.length ≤ B
  fit1 : ∀ b st, Gd b st → Fits (v1 L P1 b st) (ℓB B) ∧ v1 L P1 b st 41 = []
  fit3 : ∀ b st, Gd b st → ∀ W ∈ (M.run (v1 L P1 b st 40)).support,
    Fits (v3 L P1 P2 b st W) (ℓB B) ∧ v3 L P1 P2 b st W 35 = [] ∧ v3 L P1 P2 b st W 37 = [] ∧
      (v3 L P1 P2 b st W 29 ≠ [] → ∃ q, v3 L P1 P2 b st W 36 =
        MultiTapeTM.frame q ++ List.replicate lim true ∧ q.length ≤ Bq)

variable (Mc M : Machine) (L lim : ℕ) (P1 P2 P3 : Prog 42)

/-- **The law of the generic routine.** -/
noncomputable def gLaw {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b st : List Bool) (u : τ) : PMF ((Fin (nT Mc) → List Bool) × τ) :=
  (M.run (v1 L P1 b st 40)).bind fun W =>
    if v3 L P1 P2 b st W 29 = [] then PMF.pure (G Mc b (v3 L P1 P2 b st W), u)
    else (O' (0, MultiTapeTM.unframe (v3 L P1 P2 b st W 36)) u).map fun r =>
      (G Mc b (run P3 (Function.update (v3 L P1 P2 b st W) 37 (r.1.take lim))), r.2)

variable {Mc M L lim P1 P2 P3} {h : M.tapes ≤ Mc.tapes} {B Bq : ℕ}
  {Gd : List Bool → List Bool → Prop}

/-- The predicates of the phases. -/
def Q0 (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, Gd b st ∧ s = G Mc b (lv [] st)
def Q1 (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, Gd b st ∧ s = G Mc b (v0 L b st)
def Q2 (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, Gd b st ∧ s = G Mc b (v1 L P1 b st)
def Q3 (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st W, Gd b st ∧ W ∈ (M.run (v1 L P1 b st 40)).support ∧
    s = G Mc b (Function.update (v1 L P1 b st) 41 W)
def Q4 (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st W, Gd b st ∧ W ∈ (M.run (v1 L P1 b st 40)).support ∧ s = G Mc b (v3 L P1 P2 b st W)
def QQ (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st W, Gd b st ∧ W ∈ (M.run (v1 L P1 b st 40)).support ∧ v3 L P1 P2 b st W 29 ≠ [] ∧
    s = G Mc b (v3 L P1 P2 b st W)
def QD (Gd : List Bool → List Bool → Prop) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st W R, Gd b st ∧ W ∈ (M.run (v1 L P1 b st 40)).support ∧ R.length ≤ lim ∧
    s = G Mc b (Function.update (v3 L P1 P2 b st W) 37 R)

theorem fits_v0 {b st : List Bool} (hs : st.length ≤ B) (hL : L + 1 ≤ B) :
    Fits (v0 L b st) (ℓB B) := by
  refine fits_upd (fits_lv (by simp) hs) 39 ?_
  have := List.length_take_le (L + 1) b; omega

theorem gHyp_wf1 (hg : GHyp M L lim B Bq P1 P2 P3 Gd) : P1.WF := wf_of_lf _ hg.lf1
theorem gHyp_wf2 (hg : GHyp M L lim B Bq P1 P2 P3 Gd) : P2.WF := wf_of_lf _ hg.lf2
theorem gHyp_wf3 (hg : GHyp M L lim B Bq P1 P2 P3 Gd) : P3.WF := wf_of_lf _ hg.lf3

theorem lf_nop2' : (Prog.nop (2 : Fin 42)).LoopFree := by simp [Prog.nop, Prog.LoopFree]

/-- **The specification of the generic routine.** -/
theorem sruns_gMain (hg : GHyp M L lim B Bq P1 P2 P3 Gd) :
    ∃ F, SRuns (gMain Mc M h L P1 P2 P3) (gTime M L lim P1 P2 P3 B Bq) (Q0 (Mc := Mc) Gd) F ∧
      ∀ s, F s = pure (Function.update s (eT Mc tOut) ((s (eT Mc tIn)).take (L + 1))) >>=
        fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
          Prog.denote P1 (fun i => s (eW Mc i))) >>=
        fun s => ProbOracleComp.sample ((fun w => Function.update s (ePad Mc M h (outW M)) w) <$>
          M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time
            (s (ePad Mc M h (inW M)))) >>=
        fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
          Prog.denote P2 (fun i => s (eW Mc i))) >>= fun s' =>
        if s' (eW Mc 29) = [] then
          ProbOracleComp.sample ((embedF (eW Mc) s') <$>
            Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW Mc i)))
        else ((fun w => Function.update s' (eQ Mc tOut) (w.take lim)) <$>
          ProbOracleComp.query ((0 : Fin 1), MultiTapeTM.unframe (s' (eQ Mc tIn)))) >>= fun s =>
          ProbOracleComp.sample ((embedF (eW Mc) s) <$>
            Prog.denote P3 (fun i => s (eW Mc i))) := by
  have hBL : L + 1 ≤ B := by have := hg.hB; omega
  have hBl : lim ≤ B := by have := hg.hB; omega
  have hBt : M.time ≤ B := by have := hg.hB; omega
  -- the phases
  have sT : SRuns (gT Mc L) (takeTime L) (Q0 (Mc := Mc) Gd)
      (fun s => pure (Function.update s (eT Mc tOut) ((s (eT Mc tIn)).take (L + 1)))) :=
    (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨b, st, _, hs⟩ => by
      subst hs; rw [eT_out, eT_2]; simp [lv]
  have sA : SRuns (gA Mc P1) (Prog.timeBoundT P1 (ℓB B)) (Q1 (L := L) (Mc := Mc) Gd)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote P1 (fun i => s (eW Mc i)))) :=
    ((srunsView Mc _ (gHyp_wf1 hg) (ℓB B)).lift).mono le_rfl fun s ⟨b, st, hgd, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_v0 (hg.st_le b st hgd) hBL
  have sM : SRuns (gM Mc M h) (machTime M) (Q2 (L := L) (P1 := P1) (Mc := Mc) Gd)
      (fun s => ProbOracleComp.sample ((fun w => Function.update s (ePad Mc M h (outW M)) w) <$>
        M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time
          (s (ePad Mc M h (inW M))))) :=
    ((srunsMach M (ePad Mc M h)).lift).mono le_rfl fun s ⟨b, st, hgd, hs⟩ => by
      subst hs
      intro j hj
      by_cases hjo : j = outW M
      · subst hjo
        rw [ePad_outW, G_eW]
        exact (hg.fit1 b st hgd).2
      · exact G_big b _ _ (by rw [ePad_other _ _ _ j hj hjo]; omega)
  have sC : SRuns (gC Mc P2) (Prog.timeBoundT P2 (ℓB B)) (Q3 (L := L) (P1 := P1) (M := M)
      (Mc := Mc) Gd)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote P2 (fun i => s (eW Mc i)))) :=
    ((srunsView Mc _ (gHyp_wf2 hg) (ℓB B)).lift).mono le_rfl
      fun s ⟨b, st, W, hgd, hW, hs⟩ => by
        subst hs; rw [G_comp]
        refine fits_upd (hg.fit1 b st hgd).1 41 ?_
        exact (length_le_time_of_mem M _ W hW).trans hBt
  have sQ : SRuns (gQ Mc) (queryTime Bq lim) (QQ (L := L) (P1 := P1) (P2 := P2) (M := M)
      (Mc := Mc) Gd)
      (fun s => (fun w => Function.update s (eQ Mc tOut) (w.take lim)) <$>
        ProbOracleComp.query ((0 : Fin 1), MultiTapeTM.unframe (s (eQ Mc tIn)))) :=
    (srunsQuery (0 : Fin 1) (eQ Mc) lim Bq (fun s => MultiTapeTM.unframe (s (eQ Mc tIn)))).mono
      le_rfl fun s ⟨b, st, W, hgd, hW, h29, hs⟩ => by
        subst hs
        obtain ⟨_, h35, h37, hq⟩ := hg.fit3 b st hgd W hW
        obtain ⟨q, hq36, hql⟩ := hq h29
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [eQ_in, G_eW, hq36, MultiTapeTM.unframe_frame_append]
        · rw [eQ_in, G_eW, hq36, MultiTapeTM.unframe_frame_append]; exact hql
        · rw [eQ_out, G_eW, h37]
        · rw [eQ_2, G_eW, h35]
  have sD : SRuns (gD Mc P3) (Prog.timeBoundT P3 (ℓB B)) (QD (L := L) (P1 := P1) (P2 := P2)
      (M := M) (lim := lim) (Mc := Mc) Gd)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote P3 (fun i => s (eW Mc i)))) :=
    ((srunsView Mc _ (gHyp_wf3 hg) (ℓB B)).lift).mono le_rfl
      fun s ⟨b, st, W, R, hgd, hW, hR, hs⟩ => by
        subst hs; rw [G_comp]
        exact fits_upd (hg.fit3 b st hgd W hW).1 37 (hR.trans hBl)
  have sZ : SRuns (gZ Mc) (Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B))
      (Q4 (L := L) (P1 := P1) (P2 := P2) (M := M) (Mc := Mc) Gd)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s (eW Mc i)))) :=
    ((srunsView Mc _ (wf_of_lf _ lf_nop2') (ℓB B)).lift).mono le_rfl
      fun s ⟨b, st, W, hgd, hW, hs⟩ => by
        subst hs; rw [G_comp]; exact (hg.fit3 b st hgd W hW).1
  -- the composition
  have hQD := sQ.seq sD fun s hs a ha => by
    obtain ⟨b, st, W, hgd, hW, _, rfl⟩ := hs
    obtain ⟨w, -, rfl⟩ := supp_map ha
    rw [eQ_out, update_G]
    exact ⟨b, st, W, w.take lim, hgd, hW, List.length_take_le _ _, rfl⟩
  have hBr := SRuns.branch (eW Mc 29)
    (hQD.mono (t' := gBr lim P3 B Bq) (by unfold gBr; omega) fun s h => h)
    (sZ.mono (t' := gBr lim P3 B Bq) (by unfold gBr; omega) fun s h => h)
  have hCB := sC.seq hBr fun s hs a ha => by
    obtain ⟨b, st, W, hgd, hW, rfl⟩ := hs
    rw [supp_view _ hg.cf2 ha, G_eW]
    exact ⟨fun h29 => ⟨b, st, W, hgd, hW, h29, rfl⟩, fun _ => ⟨b, st, W, hgd, hW, rfl⟩⟩
  have hMCB := sM.seq hCB fun s hs a ha => by
    obtain ⟨b, st, hgd, rfl⟩ := hs
    have h' := supp_sample ha
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h'
    obtain ⟨W, hW, rfl⟩ := h'
    rw [ePad_outW, update_G]
    refine ⟨b, st, W, hgd, ?_, rfl⟩
    rw [ePad_inW, G_eW] at hW
    exact hW
  have hAMCB := sA.seq hMCB fun s hs a ha => by
    obtain ⟨b, st, hgd, rfl⟩ := hs
    rw [supp_view _ hg.cf1 ha]
    exact ⟨b, st, hgd, rfl⟩
  have hAll := sT.seq hAMCB fun s hs a ha => by
    obtain ⟨b, st, hgd, rfl⟩ := hs
    rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
    exact ⟨b, st, hgd, rfl⟩
  exact ⟨_, hAll, fun s => rfl⟩

/-- **The generic routine realizes `gLaw`** on the good pairs. -/
theorem fwdRuns_gR {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hg : GHyp M L lim B Bq P1 P2 P3 Gd) (b st : List Bool) (hgd : Gd b st) :
    Relay.FwdRuns O' (gR Mc M h L lim P1 P2 P3 B Bq) (G Mc b (lv [] st))
      (fun u => gLaw Mc M L lim P1 P2 P3 O' b st u) := by
  obtain ⟨F, hF, hFeq⟩ := sruns_gMain (Mc := Mc) (h := h) hg
  have hr := fwdRuns_of_sruns O' _ _ hF _ ⟨b, st, hgd, rfl⟩
  have e : (fun u => ProbOracleComp.runWith O' (F (G Mc b (lv [] st))) u) =
      fun u => gLaw Mc M L lim P1 P2 P3 O' b st u := by
    funext u
    rw [hFeq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [eT_out, eT_in, G_zero, update_G, ProbOracleComp.runWith_sample,
      eval_viewCF _ hg.cf1, PMF.pure_map, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_sample, ePad_inW, ePad_outW, G_eW, ProbComp.eval_map,
      PMF.map_comp, PMF.bind_map]
    unfold gLaw
    rw [show ProbComp.eval (M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time
      (run P1 (Function.update (lv [] st) 39 (b.take (L + 1))) 40)) = M.run (v1 L P1 b st 40)
      from rfl]
    apply Probability.PMF.bind_congr_on_support
    intro W _
    simp only [Function.comp_apply]
    rw [update_G, ProbOracleComp.runWith_sample, eval_viewCF _ hg.cf2, PMF.pure_map,
      PMF.pure_bind]
    dsimp only
    simp only [G_eW]
    by_cases h29 : v3 L P1 P2 b st W 29 = []
    · rw [if_pos h29, if_pos h29, ProbOracleComp.runWith_sample,
        denote_eq_run_of_coinFree _ cf_nop2, run_nop, map_pure, ProbComp.eval_pure, PMF.pure_map,
        embedF_G]
    · rw [if_neg h29, if_neg h29]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
      rw [← PMF.bind_pure_comp]
      rw [eQ_in, G_eW]
      congr 1
      funext r
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
      rw [eQ_out, update_G, eval_viewCF _ hg.cf3, PMF.pure_map]
  rw [e] at hr
  exact hr

end Law

end Foundations.HashSignS
