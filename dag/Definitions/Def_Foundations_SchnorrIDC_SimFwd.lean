import Definitions.Def_Foundations_SchnorrIDC_SimProgs

/-!
# Schnorr identification, eavesdropping: the forwarding and input routines of the simulator

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). Generic routines (for any machine block `Mc`, on the
tapes of `Def_Foundations_EtM_RedCore`) used for the channels `1–4` of the joint oracle `ojS`
(`Def_Foundations_SchnorrIDC_SimOracle`):

* **`fMain op L K J lim N sf`** (channels `1, 2, 3`): the prefix phase (`C = take (L+1) b`), stage
  `fA` (flag `|C| ≤ K`, query `take J C`), then on the flag the query phase to the host's channel
  `op` and stage `fC` (the answer cut to `lim` bits; with `sf` the state's first bit is set),
  otherwise nothing. Law (`fwdRuns_fMain`): from `layout b [] st`,
  `if |C| ≤ K then O' (op, take J C) ↦ layout b (take lim r) (stC sf st) else layout b [] st`.
* **`iMain L N`** (channel `4`): the prefix phase, then `p4`: the state `f :: x` becomes
  `f :: take (L+1) b` (`fwdRuns_iMain`).

The clocks do not depend on the query `b`, only on the view bound `B`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

/-- The constant view bound. -/
def ℓB (B : ℕ) : Fin 42 → ℕ := fun _ => B

/-! ### The forwarding routine -/

section Fwd

variable (Mc : Machine) (op : Fin 3) (L K J lim N B : ℕ) (sf : Bool)

/-- The phases. -/
noncomputable def fT := takePhase (Op := Fin 3) L (eT Mc)
noncomputable def fAp := liftOps (ops' := 3) (viewPhase Mc (fA K J lim N))
noncomputable def fQ := queryPhase op (eQ Mc)
noncomputable def fCp := liftOps (ops' := 3) (viewPhase Mc (fC sf))
noncomputable def fZ := liftOps (ops' := 3) (viewPhase Mc (Prog.nop 2))

/-- **The forwarding routine's machine.** -/
noncomputable def fMain :=
  ((fT Mc L).seq (fAp Mc K J lim N)).seq (MultiTapePTM.branch (eW Mc 29)
    ((fQ Mc op).seq (fCp Mc sf)) (fZ Mc))

/-- Its clock. -/
noncomputable def fTime : ℕ :=
  takeTime L + Prog.timeBoundT (fA K J lim N) (ℓB B) +
    (queryTime J lim + Prog.timeBoundT (fC sf) (ℓB B) + Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B)
      + 1)

/-- **The forwarding routine.** -/
noncomputable def fR : Relay.FwdRoutine (nT Mc) 3 :=
  fwdF (fMain Mc op L K J lim N sf) (fTime L K J lim N B sf)

/-- The query sent to the host. -/
def fQf (s : Fin (nT Mc) → List Bool) : List Bool := ((s 0).take (L + 1)).take J

/-- The predicates of the phases. -/
def F0 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, st.length ≤ Ns ∧ s = G Mc b (lv [] st)
def F1 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, st.length ≤ Ns ∧ s = G Mc b (Function.update (lv [] st) 39 (b.take (L + 1)))
def FQ (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, st.length ≤ Ns ∧ gF K (b.take (L + 1)) = true ∧
    s = G Mc b (vF K J lim st (b.take (L + 1)))
def F3 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st R, st.length ≤ Ns ∧ R.length ≤ lim ∧ gF K (b.take (L + 1)) = true ∧
    s = G Mc b (Function.update (vF K J lim st (b.take (L + 1))) 37 R)
def FZ (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, st.length ≤ Ns ∧ gF K (b.take (L + 1)) = false ∧
    s = G Mc b (vF K J lim st (b.take (L + 1)))

theorem take_upd (b st : List Bool) :
    Function.update (G Mc b (lv [] st)) (eT Mc tOut)
      ((G Mc b (lv [] st) (eT Mc tIn)).take (L + 1)) =
      G Mc b (Function.update (lv [] st) 39 (b.take (L + 1))) := by
  rw [eT_out, eT_in, G_zero, update_G]

theorem vF_blank (st C : List Bool) (j : Fin 42) (h2 : j ≠ 2) (h29 : j ≠ 29) (h36 : j ≠ 36) :
    vF K J lim st C j = [] := by
  simp [vF, h2, h29, h36]

theorem vF_false (st C : List Bool) (h : gF K C = false) : vF K J lim st C = lv [] st := by
  funext i
  simp only [vF, h, lv, EtMM.flagW]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · simp [h1, h2]

theorem fits_vF {Ns : ℕ} {st C : List Bool} (hs : st.length ≤ Ns) (hB1 : Ns ≤ B)
    (hB2 : 2 * J + 1 + lim ≤ B) : Fits (vF K J lim st C) (ℓB B) := by
  intro j
  simp only [vF, ℓB]
  split_ifs
  · omega
  · unfold EtMM.flagW; split_ifs <;> simp <;> omega
  · simp only [List.length_append, Prog.length_frame, List.length_replicate]
    have := List.length_take_le J C; omega
  · simp
  · simp

variable {Mc op L K J lim N B sf}

theorem srT (Ns : ℕ) : SRuns (fT Mc L) (takeTime L) (F0 Mc Ns)
    (fun s => pure (Function.update s (eT Mc tOut) ((s (eT Mc tIn)).take (L + 1)))) :=
  (srunsTake (Op := Fin 3) _ _).mono le_rfl fun s ⟨b, st, _, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem srA (Ns : ℕ) (hB0 : Ns ≤ B) (hB1 : L + 1 ≤ B) :
    SRuns (fAp Mc K J lim N) (Prog.timeBoundT (fA K J lim N) (ℓB B)) (F1 Mc L Ns)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (fA K J lim N) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_of_lf _ (lf_fA _ _ _ _)) (ℓB B)).lift).mono le_rfl
    fun s ⟨b, st, hst, hs⟩ => by
      subst hs; rw [G_comp]
      refine fits_upd (fits_lv (by simp) (by omega)) 39 ?_
      have := List.length_take_le (L + 1) b; omega

theorem srQ (Ns : ℕ) : SRuns (fQ Mc op) (queryTime J lim) (FQ Mc L K J lim Ns)
    (fun s => (fun w => Function.update s (eQ Mc tOut) (w.take lim)) <$>
      ProbOracleComp.query (op, fQf Mc L J s)) :=
  (srunsQuery op (eQ Mc) lim J (fQf Mc L J)).mono le_rfl fun s ⟨b, st, _, hg, hs⟩ => by
    subst hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eQ_in, G_eW]; simp [vF, hg, fQf]
    · simp [fQf]
    · rw [eQ_out, G_eW, vF_blank _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    · rw [eQ_2, G_eW, vF_blank _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem srC (Ns : ℕ) (hB0 : Ns ≤ B) (hB2 : 2 * J + 1 + lim ≤ B) :
    SRuns (fCp Mc sf) (Prog.timeBoundT (fC sf) (ℓB B)) (F3 Mc L K J lim Ns)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (fC sf) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_of_lf _ (lf_fC _)) (ℓB B)).lift).mono le_rfl
    fun s ⟨b, st, R, hst, hR, _, hs⟩ => by
      subst hs; rw [G_comp]
      exact fits_upd (fits_vF K J lim B hst hB0 hB2) 37 (by omega)

theorem srZ (Ns : ℕ) (hB0 : Ns ≤ B) (hB2 : 2 * J + 1 + lim ≤ B) :
    SRuns (fZ Mc) (Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B)) (FZ Mc L K J lim Ns)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_of_lf _ lf_nop2) (ℓB B)).lift).mono le_rfl
    fun s ⟨b, st, hst, _, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_vF K J lim B hst hB0 hB2

theorem tA' (Ns : ℕ) (hJ : J ≤ N) {s a : Fin (nT Mc) → List Bool} (hs : F1 Mc L Ns s)
    (ha : Supp (Op := Fin 3) (ProbOracleComp.sample ((embedF (eW Mc) s) <$>
      Prog.denote (fA K J lim N) (fun i => s (eW Mc i)))) a) :
    (a (eW Mc 29) ≠ [] → FQ Mc L K J lim Ns a) ∧ (a (eW Mc 29) = [] → FZ Mc L K J lim Ns a) := by
  obtain ⟨b, st, hst, rfl⟩ := hs
  rw [supp_view _ (cf_fA _ _ _ _) ha, run_fA _ _ _ _ _ _ hJ, G_eW]
  refine ⟨fun h => ⟨b, st, hst, ?_, rfl⟩, fun h => ⟨b, st, hst, ?_, rfl⟩⟩
  · by_contra hc
    simp only [Bool.not_eq_true] at hc
    apply h; simp [vF, hc, EtMM.flagW]
  · by_contra hc
    simp only [Bool.not_eq_false] at hc
    simp [vF, hc, EtMM.flagW] at h

theorem tQ' (Ns : ℕ) {s a : Fin (nT Mc) → List Bool} (hs : FQ Mc L K J lim Ns s)
    (ha : Supp ((fun w => Function.update s (eQ Mc tOut) (w.take lim)) <$>
      ProbOracleComp.query (op, fQf Mc L J s)) a) : F3 Mc L K J lim Ns a := by
  obtain ⟨b, st, hst, hg, rfl⟩ := hs
  obtain ⟨w, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨b, st, w.take lim, hst, List.length_take_le _ _, hg, rfl⟩

/-- **The specification of the forwarding routine.** -/
theorem sruns_fMain (Ns : ℕ) (hJ : J ≤ N) (hB0 : Ns ≤ B) (hB1 : L + 1 ≤ B)
    (hB2 : 2 * J + 1 + lim ≤ B) :
    ∃ F, SRuns (fMain Mc op L K J lim N sf) (fTime L K J lim N B sf) (F0 Mc Ns) F ∧
      ∀ s, F s = (pure (Function.update s (eT Mc tOut) ((s (eT Mc tIn)).take (L + 1))) >>=
        fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
          Prog.denote (fA K J lim N) (fun i => s (eW Mc i)))) >>= fun s' =>
        if s' (eW Mc 29) = [] then
          ProbOracleComp.sample ((embedF (eW Mc) s') <$>
            Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW Mc i)))
        else ((fun w => Function.update s' (eQ Mc tOut) (w.take lim)) <$>
          ProbOracleComp.query (op, fQf Mc L J s')) >>= fun s =>
          ProbOracleComp.sample ((embedF (eW Mc) s) <$>
            Prog.denote (fC sf) (fun i => s (eW Mc i))) := by
  have hY := (srQ (Mc := Mc) (L := L) (K := K) (J := J) (lim := lim) (op := op) Ns).seq
    (srC (Mc := Mc) (L := L) (K := K) (J := J) (lim := lim) (sf := sf) Ns hB0 hB2)
    fun s hs a ha => tQ' Ns hs ha
  have hBr := SRuns.branch (eW Mc 29)
    (hY.mono (t' := queryTime J lim + Prog.timeBoundT (fC sf) (ℓB B) +
      Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B)) (by omega) fun s h => h)
    ((srZ (Mc := Mc) (L := L) (K := K) (J := J) (lim := lim) Ns hB0 hB2).mono (t' := queryTime J lim + Prog.timeBoundT (fC sf) (ℓB B) +
      Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B)) (by omega) fun s h => h)
  have hTA := (srT (Mc := Mc) (L := L) Ns).seq (srA (K := K) (J := J) (lim := lim) (N := N) Ns hB0 hB1)
    fun s hs a ha => by
      obtain ⟨b, st, hst, rfl⟩ := hs
      rw [supp_pure ha, take_upd]
      exact ⟨b, st, hst, rfl⟩
  have hAll := hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    obtain ⟨b, st, hst, rfl⟩ := hs
    rw [supp_pure h1, take_upd] at h2
    exact tA' Ns hJ ⟨b, st, hst, rfl⟩ h2
  exact ⟨_, hAll, fun s => rfl⟩

/-- The joint law of the forwarding routine. -/
noncomputable def fLaw {τ : Type} (O' : Fin 3 × List Bool → StateT τ PMF (List Bool))
    (op : Fin 3) (L K J lim : ℕ) (sf : Bool) (b st : List Bool) (u : τ) :
    PMF ((Fin (nT Mc) → List Bool) × τ) :=
  if gF K (b.take (L + 1)) = true then
    (O' (op, (b.take (L + 1)).take J) u).map fun r => (G Mc b (lv (r.1.take lim) (stC sf st)), r.2)
  else PMF.pure (G Mc b (lv [] st), u)

/-- **The forwarding routine realizes `fLaw`.** -/
theorem fwdRuns_fR {τ : Type} (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (Ns : ℕ)
    (hJ : J ≤ N) (hB0 : Ns ≤ B) (hB1 : L + 1 ≤ B) (hB2 : 2 * J + 1 + lim ≤ B) (b st : List Bool)
    (hst : st.length ≤ Ns) :
    Relay.FwdRuns O' (fR Mc op L K J lim N B sf) (G Mc b (lv [] st))
      (fun u => fLaw (Mc := Mc) O' op L K J lim sf b st u) := by
  obtain ⟨F, hF, hFeq⟩ := sruns_fMain (Mc := Mc) (op := op) (K := K) (sf := sf) Ns hJ hB0 hB1 hB2
  have h := fwdRuns_of_sruns O' _ _ hF _ ⟨b, st, hst, rfl⟩
  have e : (fun u => ProbOracleComp.runWith O' (F (G Mc b (lv [] st))) u) =
      fun u => fLaw (Mc := Mc) O' op L K J lim sf b st u := by
    funext u
    rw [hFeq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [take_upd, ProbOracleComp.runWith_sample, eval_viewCF _ (cf_fA _ _ _ _),
      run_fA _ _ _ _ _ _ hJ, PMF.pure_map, PMF.pure_bind]
    dsimp only
    simp only [G_eW (Mc := Mc) b _ 29]
    unfold fLaw
    by_cases hg : gF K (b.take (L + 1)) = true
    · rw [if_neg (by simp [vF, hg, EtMM.flagW]), if_pos hg]
      have hq : fQf Mc L J (G Mc b (vF K J lim st (b.take (L + 1)))) = (b.take (L + 1)).take J := by
        simp [fQf]
      rw [hq]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext r
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
      rw [eQ_out, update_G, eval_viewCF _ (cf_fC _), run_fC sf _ st (r.1.take lim)
        (by simp [vF]) (by simp), PMF.pure_map]
    · have hgf : gF K (b.take (L + 1)) = false := by simpa using hg
      rw [if_pos (by simp [vF, hgf, EtMM.flagW]), if_neg hg, ProbOracleComp.runWith_sample,
        eval_viewCF _ cf_nop2, run_nop, vF_false _ _ _ _ _ hgf, PMF.pure_map]
  rw [e] at h
  exact h

end Fwd

/-! ### The input routine -/

section Input

variable (Mc : Machine) (L N B : ℕ)

noncomputable def iT := takePhase (Op := Fin 3) L (eT Mc)
noncomputable def iA := liftOps (ops' := 3) (viewPhase Mc (p4 N))

/-- The input routine's machine. -/
noncomputable def iMain := (iT Mc L).seq (iA Mc N)

/-- Its clock. -/
noncomputable def iTime : ℕ := takeTime L + Prog.timeBoundT (p4 N) (ℓB B)

/-- **The input routine.** -/
noncomputable def iR : Relay.FwdRoutine (nT Mc) 3 := fwdF (iMain Mc L N) (iTime L N B)

variable {Mc L N B}

/-- **The input routine stores the prefix.** -/
theorem fwdRuns_iR {τ : Type} (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (Ns : ℕ)
    (hB0 : Ns ≤ B) (hB1 : L + 1 ≤ B) (hN : L + 1 ≤ N) (b : List Bool) (f : Bool) (x : List Bool)
    (hst : (f :: x).length ≤ Ns) :
    Relay.FwdRuns O' (iR Mc L N B) (G Mc b (lv [] (f :: x)))
      (fun u => PMF.pure (G Mc b (lv [] (f :: b.take (L + 1))), u)) := by
  have hA := (srT (Mc := Mc) (L := L) Ns).seq
    (((srunsView Mc _ (wf_of_lf _ (lf_p4 N)) (ℓB B)).lift (ops' := 3)).mono le_rfl
      (P' := F1 Mc L Ns) fun s ⟨b, st, hst, hs⟩ => by
        subst hs; rw [G_comp]
        refine fits_upd (fits_lv (by simp) (by omega)) 39 ?_
        have := List.length_take_le (L + 1) b; omega)
    fun s hs a ha => by
      obtain ⟨b, st, hst, rfl⟩ := hs
      rw [supp_pure ha, take_upd]
      exact ⟨b, st, hst, rfl⟩
  have h := fwdRuns_of_sruns O' _ (iTime L N B) hA _ ⟨b, f :: x, hst, rfl⟩
  have e : (fun u => ProbOracleComp.runWith O'
      ((pure (Function.update (G Mc b (lv [] (f :: x))) (eT Mc tOut)
        ((G Mc b (lv [] (f :: x)) (eT Mc tIn)).take (L + 1)))) >>= fun s =>
        ProbOracleComp.sample ((embedF (eW Mc) s) <$> Prog.denote (p4 N) (fun i => s (eW Mc i))))
        u) = fun u => PMF.pure (G Mc b (lv [] (f :: b.take (L + 1))), u) := by
    funext u
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [take_upd, ProbOracleComp.runWith_sample, eval_viewCF _ (cf_p4 _),
      run_p4 N f x _ (by have := List.length_take_le (L + 1) b; omega), PMF.pure_map]
  rw [e] at h
  exact h

end Input

end Foundations.SchnorrIDR
