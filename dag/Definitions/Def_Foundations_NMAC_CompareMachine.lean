import Definitions.Def_Foundations_NMAC_CompareLaw

/-! # A collision finder from the closed NMAC pair-preparation machine -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM
open Foundations.MRoutine Foundations.TidyRun

def mEmb (M : Machine) : Fin (mTapes M) ↪ Fin (mTapes M+8) where
  toFun i := i.castAdd 8
  inj' := fun _ _ h => Fin.ext (congrArg (fun z : Fin (mTapes M+8) => z.val) h)

def pEmb (M : Machine) : Fin 8 ↪ Fin (mTapes M+8) where
  toFun i := if i = 0 then mEmb M (outW M) else Fin.natAdd (mTapes M) i
  inj' := by
    intro i j h
    dsimp only at h
    split at h <;> split at h <;> rename_i hj
    · exact ‹i = 0›.trans hj.symm
    · have ht := (outW M).isLt
      have he := congrArg Fin.val h
      change (outW M).val = mTapes M + j.val at he
      omega
    · have ht := (outW M).isLt
      have he := congrArg Fin.val h
      change mTapes M + i.val = (outW M).val at he
      omega
    · apply Fin.ext
      have he := congrArg Fin.val h
      change mTapes M + i.val = mTapes M + j.val at he
      omega

def mid (M : Machine) (w : List Bool) : Store (mTapes M+8) :=
  Function.update (fun _ => []) (mEmb M (outW M)) w

theorem layout_mid (M : Machine) (w : List Bool) : (fun i => mid M w (pEmb M i)) = inputStore 0 w := by
  funext i
  change mid M w (if i = 0 then mEmb M (outW M) else Fin.natAdd (mTapes M) i) = inputStore 0 w i
  by_cases h : i = 0
  · subst i; simp [mid,inputStore]
  · have hn : Fin.natAdd (mTapes M) i ≠ mEmb M (outW M) := by
      intro he
      have ht := (outW M).isLt
      have hh := congrArg Fin.val he
      change mTapes M+i.val = (outW M).val at hh
      omega
    simp [mid,inputStore,h,hn]

noncomputable def totalPTM (M : Machine) (lim : ℕ) :=
  (liftOps (ops' := 1) (machPhase M (mEmb M))).seq ((post M.time lim).extendTapes (pEmb M))

noncomputable def machine (M : Machine) (lim : ℕ) : Machine 1 :=
  @Machine.ofPTMOps 1 _ _ (Fintype.ofFinite _) (totalPTM M lim) (machTime M + postTime M.time lim)

private theorem emitted {S : Type} {n : ℕ} (tm : MultiTapePTM n Bool S (Fin 1))
    (x : List Bool) (t : ℕ) {α : Type} (F : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α)
    (ws : α → Store n) (emit : α → List Bool) (h : tm.RunsWords x (fun _ => []) [] t F ws emit)
    {τ : Type} (O : Fin 1 × List Bool → StateT τ PMF (List Bool)) (u : τ) :
    ProbOracleComp.runWith O (tm.runOracle t x) u = (ProbOracleComp.runWith O F u).map (Prod.map emit id) := by
  have hs := (h τ O u (tm.initialConfig x) (Cfg.init_eq_wordsCfg tm.initial x) (fun _ => rfl)).1
  have he := congrArg (PMF.map (fun p => (p.1.output,p.2))) hs
  rw [MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  simpa only [PMF.map_comp,Function.comp_def,List.nil_append,wordsCfg,Prod.map_def,id_eq] using he

theorem run_machine (M : Machine) (lim : ℕ) (hM : ∀ w ∈ (M.run []).support, GoodWord M.time w)
    (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool))
    (hg : ∀ xs, PrefixFreePRF.IsInput p xs → ∀ y ∈ (g xs).support, y.length = lim) (x : List Bool) :
    ((machine M lim).runWith (PrefixFreePRF.pfOracle p g) x []).map Prod.fst =
      (M.run []).bind (PairMachine.compareWord p g) := by
  let S := Store (mTapes M+8)
  let rest (w : List Bool) (z : Store 8 × List Bool) : S := fun j =>
    (MultiTapeTM.partialInv (pEmb M) j).elim (mid M w j) z.1
  have h0 := runsWords_machPhase M (mEmb M) (fun _ => []) (fun _ _ => rfl) x []
  have h1 := runsWords_liftOps (ops' := 1) _ h0
  have h := h1.seq_bind (prog₂ := fun w => program w lim) (ws₂ := rest)
    (emit₂ := fun _ z => z.2) (fun a b hab => by
      have he := congrArg (fun z : S × List Bool => z.1 (mEmb M (outW M))) hab
      simpa only [Function.update_self] using he)
    (fun w τ O u v hw => by
      change (w,v) ∈ (ProbOracleComp.runWith O (sampleRun M []) u).support at hw
      rw [runWith_sampleRun] at hw
      obtain ⟨a,ha,he⟩ := (PMF.mem_support_map_iff ..).mp hw
      have hh : a = w := congrArg Prod.fst he
      subst a
      have hp := runs_post M.time lim w (hM w ha) x ([]++[])
      rw [← layout_mid] at hp
      exact hp.extendTapes (pEmb M))
  rw [machine,@Machine.runWith_ofPTMOps _ _ _ _ (Fintype.ofFinite _) (totalPTM M lim),totalPTM,emitted _ _ _ _ _ _ h,PMF.map_comp]
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_map,PMF.map_comp]
  exact law_program p g lim hg w

end Foundations.NMAC.ComparePhase
