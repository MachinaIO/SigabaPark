import Definitions.Def_Foundations_Impl_GGM_Handler
import Definitions.Def_Foundations_EtM_RedCore
import Definitions.Def_Foundations_MachineRoutine_Seq

/-!
# The generic plumbing of the GGM handler: a handler routine from a closed machine

`GGM.RoutineSpec` (`Def_Foundations_Impl_GGM_Handler`) asks, for every closed machine `M` mapping
`encodeTuple [C, enc st]` (`|C| ≤ L + 1`, `|enc st| ≤ E`) to `encodeTuple [answer, enc st']` with
a law `F C st`, for a handler routine on the inlining layout (query `0`, answer `1`, state `2`)
realizing `F (q.take (L + 1)) st` within a number of steps independent of the query length.

The routine `routM L E M` runs on the tapes of `Def_Foundations_EtM_RedCore` (`nT M`: the query,
a view of `42` tapes, the machine block), in four phases:

1. `takePhase L`: the first `L + 1` bits `C` of the query onto view `39` (`3 L + 11` steps,
   whatever the query's length);
2. `stA = frmN 40 39 N ⨾ frmN 40 2 N`: view `40 := frame C ++ frame (enc st) = encodeTuple [C, enc st]`,
   views `39` and `2` cleared;
3. `machPhase M`: `M` on view `40`, its output `w` on view `41`;
4. `stC = rdN 1 41 3 N ⨾ rdN 2 41 3 N ⨾ clear 40`: the two frames of `w = encodeTuple [a, enc st']`
   read onto the answer (view `1`) and the state (view `2`).

`N = L + E + M.time + 2` bounds every loop. The clock is `≤ 270 · X²` and `linDescFactor ≤ c · X⁶`,
`X = L + E + cost M + 1` (`routine_of_machine_main`: `RoutineSpec c 6`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GGMRoutine

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.EtMR

/-! ### Generic facts on phases -/

section Generic

variable {n : ℕ} {Op : Type} [DecidableEq Op]

/-- **Two programs with the same law against every oracle are interchangeable in a phase.** -/
theorem sruns_congr {S : Type} {m : MultiTapePTM n Bool S Op} {t : ℕ} {P}
    {F F' : (Fin n → List Bool) → ProbOracleComp (fun _ : Op × List Bool => List Bool)
      (Fin n → List Bool)}
    (h : SRuns m t P F)
    (hF : ∀ s, P s → ∀ (σ : Type) (O : Op × List Bool → StateT σ PMF (List Bool)) (u : σ),
      ProbOracleComp.runWith O (F s) u = ProbOracleComp.runWith O (F' s) u) :
    SRuns m t P F' := by
  intro s hs σ O u cfg h1 h2
  have := h s hs σ O u cfg h1 h2
  simp only at this ⊢
  rw [← hF s hs σ O u]
  exact this

variable (Mc : Machine)

/-- **A coin-free program on the view is a deterministic phase.** -/
theorem srunsViewCF (P : Prog 42) (hp : P.WF) (hc : P.CoinFree) (ℓ : Fin 42 → ℕ) :
    SRuns (Op := Empty) (viewPhase Mc P) (Prog.timeBoundT P ℓ)
      (fun s => Fits (fun i => s (eW Mc i)) ℓ)
      (fun s => pure (embedF (eW Mc) s (Prog.run P (fun i => s (eW Mc i))))) := by
  refine sruns_congr (srunsView Mc P hp ℓ) (fun s _ σ O u => ?_)
  rw [ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_map,
    denote_eq_run_of_coinFree P hc, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]

end Generic

/-! ### The programs -/

/-- Stage A: `40 := encodeTuple [C, st]` from `C` on `39` and `st` on `2`. -/
def stA (N : ℕ) : Prog 42 := frmN 40 39 N ⨾ frmN 40 2 N

/-- Stage C: the answer and the state from `encodeTuple [a, st']` on `41`; `40` cleared. -/
def stC (N : ℕ) : Prog 42 := rdN 1 41 3 N ⨾ rdN 2 41 3 N ⨾ .prim (.clear 40)

theorem lf_stA (N : ℕ) : (stA N).LoopFree := ⟨lf_frmN _ _ _, lf_frmN _ _ _⟩
theorem cf_stA (N : ℕ) : (stA N).CoinFree := cf_seq2 (cf_frmN _ _ _) (cf_frmN _ _ _)
theorem lf_stC (N : ℕ) : (stC N).LoopFree := ⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, trivial⟩
theorem cf_stC (N : ℕ) : (stC N).CoinFree :=
  cf_seq2 (cf_rdN _ _ _ _) (cf_seq2 (cf_rdN _ _ _ _) (cf_prim' _))

/-- The view after stage A. -/
def vA (C st : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] []) 40 (encodeTuple [C, st])

theorem run_stA (N : ℕ) (C st : List Bool) (hC : C.length ≤ N) (hs : st.length ≤ N) :
    Prog.run (stA N) (Function.update (lv [] st) 39 C) = vA C st := by
  rw [stA, run_seq, run_frmN (o := 40) (a := 39) (by decide) N _ (by simpa using hC)]
  rw [run_frmN (o := 40) (a := 2) (by decide) N _ (by simpa [lv] using hs)]
  funext i
  simp only [vA, Function.update_apply, lv, encodeTuple_cons, encodeTuple_nil, List.append_nil]
  by_cases h40 : i = 40
  · subst h40; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · by_cases h39 : i = 39
      · subst h39; simp
      · simp [h40, h2, h39]

theorem run_stC (N : ℕ) (C st a st' : List Bool) (ha : a.length < N) (hs : st'.length < N) :
    Prog.run (stC N) (Function.update (vA C st) 41 (encodeTuple [a, st'])) = lv a st' := by
  rw [stC, run_seq, run_seq]
  rw [run_rdN (o := 1) (x := 41) (d := 3) (by decide) (by decide) (by decide) a
    (MultiTapeTM.frame st') N _ (by simp [encodeTuple_cons, encodeTuple_nil]) (by simp [vA, lv]) ha]
  rw [run_rdN (o := 2) (x := 41) (d := 3) (by decide) (by decide) (by decide) st' [] N _
    (by simp) (by simp [vA, lv]) hs]
  funext i
  simp only [run_prim, Prim.apply, vA, Function.update_apply, lv]
  by_cases h40 : i = 40
  · subst h40; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · by_cases h41 : i = 41
      · subst h41; simp
      · by_cases h1 : i = 1
        · subst h1; simp
        · simp [h40, h2, h41, h1]

/-! ### The routine -/

section Routine

variable (L E : ℕ) (M : Machine)

/-- The bound of the loops. -/
def NN : ℕ := L + E + M.time + 2

/-- The bound on the words of the view. -/
def BB : ℕ := 2 * L + 2 * E + M.time + 10

/-- The per-tape bounds of the view. -/
def ℓB : Fin 42 → ℕ := fun _ => BB L E M

/-- The clock of the routine. -/
noncomputable def tT : ℕ :=
  takeTime L + (Prog.timeBoundT (stA (NN L E M)) (ℓB L E M) +
    (machTime M + Prog.timeBoundT (stC (NN L E M)) (ℓB L E M)))

/-- **The four phases.** -/
noncomputable def phases :=
  (takePhase (Op := Empty) L (eT M)).seq ((viewPhase M (stA (NN L E M))).seq
    ((machPhase M (eB M)).seq (viewPhase M (stC (NN L E M)))))

/-- **The handler routine.** -/
noncomputable def routM (T : ℕ) : Routine (42 + mTapes M + 3) := routineF (phases L E M) T

theorem eT_out : eT M tOut = eW M 39 := rfl
theorem eT_in : eT M tIn = 0 := rfl
theorem eT_two : eT M 2 = eW M 38 := rfl

theorem len_pair (C st : List Bool) :
    (encodeTuple [C, st]).length = 2 * C.length + 2 * st.length + 2 := by
  rw [GGM.length_encodeTuple']; simp; ring

theorem fits_s1 (C es : List Bool) (hC : C.length ≤ L + 1) (hE : es.length ≤ E) :
    Fits (Function.update (lv [] es) 39 C) (ℓB L E M) := by
  intro i
  simp only [Function.update_apply, lv, ℓB, BB]
  split_ifs <;> (try simp) <;> omega

theorem fits_s3 (C es w : List Bool) (hC : C.length ≤ L + 1) (hE : es.length ≤ E)
    (hw : w.length ≤ M.time) :
    Fits (Function.update (vA C es) 41 w) (ℓB L E M) := by
  intro i
  have := len_pair C es
  simp only [Function.update_apply, vA, lv, ℓB, BB]
  split_ifs <;> (try simp) <;> omega

/-- **The law of the routine**: from the layout with the query `q` and the state word `es`, the
routine halts within `tT` steps with the law of `M` on `encodeTuple [q.take (L + 1), es]`, decoded
by stage C. -/
theorem runsIn_routM (T : ℕ) (q es : List Bool) (hE : es.length ≤ E) :
    (routM L E M T).RunsIn (tT L E M) (Inline.layout q [] es)
      ((M.run (encodeTuple [q.take (L + 1), es])).map fun w =>
        G M q (Prog.run (stC (NN L E M)) (Function.update (vA (q.take (L + 1)) es) 41 w))) := by
  set N := NN L E M
  set C := q.take (L + 1) with hCdef
  have hC : C.length ≤ L + 1 := List.length_take_le _ _
  set x := encodeTuple [C, es]
  set s0 := G M q (lv [] es)
  set s1 := G M q (Function.update (lv [] es) 39 C)
  set s2 := G M q (vA C es)
  set s3 := fun w => G M q (Function.update (vA C es) 41 w)
  -- phase 1
  have h1 : SRuns (takePhase (Op := Empty) L (eT M)) (takeTime L) (fun s => s = s0)
      (fun _ => pure s1) := by
    refine sruns_congr ((srunsTake (Op := Empty) L (eT M)).mono le_rfl (fun s hs => ?_))
      (fun s hs σ O u => ?_)
    · subst hs; rw [eT_out, eT_two]; simp [s0, lv]
    · subst hs
      simp only [s0, s1]
      rw [eT_out, eT_in, G_zero, update_G]
  -- phase 2
  have h2 : SRuns (viewPhase M (stA N)) (Prog.timeBoundT (stA N) (ℓB L E M)) (fun s => s = s1)
      (fun _ => pure s2) := by
    refine sruns_congr ((srunsViewCF M (stA N) (wf_of_lf _ (lf_stA N)) (cf_stA N)
      (ℓB L E M)).mono le_rfl (fun s hs => ?_)) (fun s hs σ O u => ?_)
    · subst hs; simp only [s1]; rw [G_comp]; exact fits_s1 L E M C es hC hE
    · subst hs
      simp only [s1, s2]
      rw [G_comp, embedF_G, run_stA N C es (by unfold N NN; omega) (by unfold N NN; omega)]
  -- phase 3
  have h3 : SRuns (machPhase M (eB M)) (machTime M) (fun s => s = s2)
      (fun _ => ProbOracleComp.sample (s3 <$>
        M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time x)) := by
    refine sruns_congr ((srunsMach M (eB M)).mono le_rfl (fun s hs => ?_))
      (fun s hs σ O u => ?_)
    · subst hs
      intro j hj
      by_cases ho : j = outW M
      · subst ho; simp only [s2]; rw [eB_outW, G_eW]; simp [vA, lv]
      · exact G_big _ _ _ (by rw [eB_other M j hj ho]; omega)
    · subst hs
      simp only [s2]
      rw [eB_inW, eB_outW, G_eW]
      simp only [s3, update_G, vA, Function.update_self]
      rfl
  -- phase 4
  have h4 := (srunsViewCF M (stC N) (wf_of_lf _ (lf_stC N)) (cf_stC N) (ℓB L E M)).mono le_rfl
    (P' := fun s => ∃ w ∈ (M.run x).support, s = s3 w) (fun s ⟨w, hw, hs⟩ => by
      subst hs
      simp only [s3]
      rw [G_comp]
      exact fits_s3 L E M C es w hC hE (length_le_time_of_mem M x w hw))
  have h34 := SRuns.seq h3 h4 (fun s hs a ha => by
    have := supp_sample ha
    rw [ProbComp.eval_map] at this
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp this
    exact ⟨w, hw, rfl⟩)
  have h234 := SRuns.seq h2 h34 (fun s hs a ha => supp_pure ha)
  have h1234 := SRuns.seq h1 h234 (fun s hs a ha => supp_pure ha)
  have hR := runsIn_of_sruns _ T _ h1234 s0 rfl
  have hs0 : Inline.layout (m := 42 + mTapes M) q [] es = s0 := layout_G q [] es
  unfold routM phases
  rw [hs0]
  convert hR using 1
  all_goals try rfl
  rw [runWith_noO_bind, runWith_noO_bind, runWith_noO_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind, runWith_noO_sample,
    ProbComp.eval_map, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, s3, G_comp, embedF_G]

end Routine

/-! ### Costs -/

section Cost

theorem size_le_pcount42 : ∀ (p : Prog 42), p.LoopFree → p.size ≤ 60 * pcount p
  | .prim a, _ => by cases a <;> simp [Prog.size, pcount, Prim.pad]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq p q, h => by
    have := size_le_pcount42 p h.1; have := size_le_pcount42 q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ p q, h => by
    have := size_le_pcount42 p h.1; have := size_le_pcount42 q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ p q, h => by
    have := size_le_pcount42 p h.1; have := size_le_pcount42 q h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

theorem pow_tapes_le' (M : Machine) : 3 ^ M.tapes ≤ M.cost := by
  have hs : 1 ≤ M.states := Fin.pos M.machine.initial
  have : 3 ^ M.tapes ≤ M.descLen := by
    unfold Machine.descLen Machine.entryBits
    have h1 : 1 ≤ 6 * M.states * 3 ^ (0 : ℕ) *
        (4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size) := by
      have : 0 < 4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size := by omega
      apply Nat.succ_le_of_lt
      positivity
    calc 3 ^ M.tapes = 3 ^ M.tapes * 1 := by ring
      _ ≤ 3 ^ M.tapes * (6 * M.states * 3 ^ (0 : ℕ) *
          (4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  unfold Machine.cost; omega

theorem tapes_le' (M : Machine) : M.tapes ≤ M.cost :=
  (Nat.lt_pow_self (by norm_num)).le.trans (pow_tapes_le' M)

theorem time_le_cost' (M : Machine) : M.time ≤ M.cost := by unfold Machine.cost; omega

theorem machTime_le' (M : Machine) : machTime M ≤ 30 * M.cost ^ 2 := by
  have h1 := M.one_le_cost
  have h2 := tapes_le' M
  have h3 := time_le_cost' M
  unfold machTime TidyRun.tidyTime TidyRun.cleanTime
  have : M.tapes * (5 * M.time + 5) ≤ M.cost * (5 * M.cost + 5) := Nat.mul_le_mul h2 (by omega)
  have h4 : M.cost ≤ M.cost ^ 2 := by nlinarith
  nlinarith

theorem size_le_self'' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem tb_gen' {T pc B c f X : ℕ} (hT : T ≤ pc * (2 * (B + pc) + 5))
    (h1 : pc ≤ c * X) (h2 : B ≤ f * X) (hX : 1 ≤ X) : T ≤ c * (2 * f + 2 * c + 5) * X ^ 2 := by
  calc T ≤ pc * (2 * (B + pc) + 5) := hT
    _ ≤ (c * X) * (2 * (f * X + c * X) + 5 * X) := by gcongr; omega
    _ = c * (2 * f + 2 * c + 5) * X ^ 2 := by ring

theorem pcount_stA (N : ℕ) : pcount (stA N) = 10 * N + 4 := by
  simp only [stA, pcount, pcount_frmN]; ring

theorem pcount_stC (N : ℕ) : pcount (stC N) = 16 * N + 5 := by
  simp only [stC, pcount, pcount_rdN]; ring

variable (L E : ℕ) (M : Machine)

/-- The size parameter. -/
def XX : ℕ := L + E + M.cost + 1

theorem one_le_XX : 1 ≤ XX L E M := by unfold XX; omega

theorem NN_le : NN L E M ≤ 2 * XX L E M := by
  have := time_le_cost' M; unfold NN XX; omega

theorem BB_le : BB L E M ≤ 12 * XX L E M := by
  have := time_le_cost' M; unfold BB XX; omega

theorem cost_le_XX : M.cost ≤ XX L E M := by unfold XX; omega

/-- **The clock**: `tT ≤ 5703 · X²`. -/
theorem tT_le : tT L E M ≤ 5703 * XX L E M ^ 2 := by
  set X := XX L E M
  have hX := one_le_XX L E M
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hN := NN_le L E M
  have hB := BB_le L E M
  have hA : pcount (stA (NN L E M)) ≤ 24 * X := by rw [pcount_stA]; omega
  have hC : pcount (stC (NN L E M)) ≤ 37 * X := by rw [pcount_stC]; omega
  have tA := tb_gen' (Prog.timeBoundT_le_pcount _ (lf_stA _) (ℓB L E M) (M := BB L E M)
    (fun _ => le_rfl)) hA hB hX
  have tC := tb_gen' (Prog.timeBoundT_le_pcount _ (lf_stC _) (ℓB L E M) (M := BB L E M)
    (fun _ => le_rfl)) hC hB hX
  have tM : machTime M ≤ 30 * X ^ 2 :=
    (machTime_le' M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost_le_XX L E M) 2))
  have tK : takeTime L ≤ 14 * X ^ 2 := by unfold takeTime; have : L ≤ X := by unfold X XX; omega
                                          nlinarith
  unfold tT
  norm_num at tA tC
  omega

/-- The number of states of the routine. -/
theorem states_routM (T : ℕ) : (routM L E M T).states =
    (2 * L + 10) + ((stA (NN L E M)).size + (machStates M + (stC (NN L E M)).size)) := by
  unfold routM phases
  rw [states_routineF, Nat.card_sum, natCard_takePhase, Nat.card_sum, Nat.card_sum,
    natCard_machPhase, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Prog.card_state,
    Prog.card_state]

theorem states_routM_le (T : ℕ) : (routM L E M T).states ≤ 3692 * XX L E M ^ 2 := by
  set X := XX L E M
  have hX := one_le_XX L E M
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hN := NN_le L E M
  have hA : (stA (NN L E M)).size ≤ 60 * (24 * X) :=
    (size_le_pcount42 _ (lf_stA _)).trans (by rw [pcount_stA]; omega)
  have hC : (stC (NN L E M)).size ≤ 60 * (37 * X) :=
    (size_le_pcount42 _ (lf_stC _)).trans (by rw [pcount_stC]; omega)
  have hM : machStates M ≤ 20 * X ^ 2 :=
    (machStates_le M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost_le_XX L E M) 2))
  have hL : L ≤ X := by unfold X XX; omega
  rw [states_routM]
  omega

/-- The constant of the description factor. -/
def KD : ℕ := 360 * 3 ^ 49 * 3706 * 3922

/-- **The description factor**: `linDescFactor ≤ KD · X⁶`. -/
theorem linDescFactor_routM_le (T : ℕ) :
    linDescFactor (fun _ : Fin 1 => routM L E M T) ≤ KD * XX L E M ^ 6 := by
  set X := XX L E M
  have hX := one_le_XX L E M
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hS : (routM L E M T).states ≤ 3692 * X ^ 2 := states_routM_le L E M T
  set Z := 1 + ∑ _o : Fin 1, (9 + (routM L E M T).states) with hZ
  have hZ' : Z ≤ 3702 * X ^ 2 := by
    rw [hZ, Fin.sum_univ_one]; omega
  have hk3 : 3 ^ M.tapes ≤ X := (pow_tapes_le' M).trans (cost_le_XX L E M)
  have hk : M.tapes ≤ X := (tapes_le' M).trans (cost_le_XX L E M)
  have h1 : 3 ^ (2 * 1 + 2 + (42 + mTapes M)) ≤ 3 ^ 49 * X ^ 2 := by
    rw [show 2 * 1 + 2 + (42 + mTapes M) = 49 + 2 * M.tapes by simp [mTapes]; ring, pow_add,
      pow_mul']
    refine Nat.mul_le_mul_left _ ?_
    calc (3 ^ M.tapes) ^ 2 = 3 ^ M.tapes * 3 ^ M.tapes := sq _
      _ ≤ X * X := Nat.mul_le_mul hk3 hk3
      _ = X ^ 2 := (sq X).symm
  have h2 : Z + 4 ≤ 3706 * X ^ 2 := by omega
  have hsz := size_le_self'' Z
  have h3 : 4 * (2 * 1 + 2 + (42 + mTapes M)) + 14 + Nat.size Z ≤ 3922 * X ^ 2 := by
    simp only [mTapes]; omega
  unfold linDescFactor
  simp only [← hZ]
  calc 360 * 3 ^ (2 * 1 + 2 + (42 + mTapes M)) * (Z + 4) *
        (4 * (2 * 1 + 2 + (42 + mTapes M)) + 14 + Nat.size Z)
      ≤ 360 * (3 ^ 49 * X ^ 2) * (3706 * X ^ 2) * (3922 * X ^ 2) := by gcongr
    _ = KD * X ^ 6 := by unfold KD; ring

end Cost

/-! ### The specification -/

/-- **The generic plumbing** (`GGM.RoutineSpec`) with the constants `KD + 5703` and `6`. -/
theorem routine_of_machine_main : GGM.RoutineSpec (KD + 5703) 6 := by
  intro L E M σ enc P F hE hlaw
  have hX := one_le_XX L E M
  have hX6 : XX L E M ^ 2 ≤ XX L E M ^ 6 := Nat.pow_le_pow_right hX (by norm_num)
  refine ⟨42 + mTapes M, routM L E M (tT L E M), fun q st hst => ?_, ?_⟩
  · have h := runsIn_routM L E M (tT L E M) q (enc st) (hE st hst)
    rw [hlaw _ _ (List.length_take_le _ _) hst, PMF.map_comp] at h
    have key : (F (q.take (L + 1)) st).map ((fun w => G M q (Prog.run (stC (NN L E M))
        (Function.update (vA (q.take (L + 1)) (enc st)) 41 w))) ∘
          fun y => encodeTuple [y.1, enc y.2]) =
        (F (q.take (L + 1)) st).map (fun y => Inline.layout q y.1 (enc y.2)) := by
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro y hy
      have hw : encodeTuple [y.1, enc y.2] ∈
          (M.run (encodeTuple [q.take (L + 1), enc st])).support := by
        rw [hlaw _ _ (List.length_take_le _ _) hst]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
      have hl := length_le_time_of_mem M _ _ hw
      rw [len_pair] at hl
      simp only [Function.comp_apply]
      rw [run_stC (NN L E M) _ _ y.1 (enc y.2) (by unfold NN; omega) (by unfold NN; omega),
        ← layout_G]
    rw [key] at h
    refine h.mono ?_
    have := tT_le L E M
    have : 5703 * XX L E M ^ 2 ≤ (KD + 5703) * XX L E M ^ 6 := by
      calc 5703 * XX L E M ^ 2 ≤ 5703 * XX L E M ^ 6 := Nat.mul_le_mul_left _ hX6
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    unfold XX at *
    omega
  · have h := linDescFactor_routM_le L E M (tT L E M)
    have : KD * XX L E M ^ 6 ≤ (KD + 5703) * XX L E M ^ 6 := Nat.mul_le_mul_right _ (by omega)
    exact h.trans this

end Foundations.GGMRoutine
