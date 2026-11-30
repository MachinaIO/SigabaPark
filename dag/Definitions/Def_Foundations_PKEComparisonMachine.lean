import Definitions.Def_Foundations_PKEComparisonProbe

/-! Load the public input, compute the reference word locally, issue one fixed
query and compare. Every stage runs within its prescribed clock. -/
namespace Foundations.PKE.ComparisonProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM MRoutine TidyRun
open NMAC.ComparePhase (mEmb pEmb)
def inPort (M : Machine) := mEmb M (inW M)
def outPort (M : Machine) := mEmb M (outW M)
def saved (M : Machine) (x w : W) := Function.update (inputStore (inPort M) x) (outPort M) w

theorem layout (M : Machine) (x w : W) :
    (fun i => saved M x w (pEmb M i)) = inputStore 0 w := by
  funext i
  change saved M x w (if i=0 then outPort M else Fin.natAdd (mTapes M) i) = inputStore 0 w i
  by_cases hh : i=0
  · subst i; simp [saved,pEmb,outPort,inputStore]
  · have apart (a : Fin (mTapes M)) : Fin.natAdd (mTapes M) i ≠ mEmb M a := by
      intro e
      have h := congrArg Fin.val e
      change mTapes M + i.val = a.val at h
      omega
    simp [saved,inputStore,pEmb,hh,inPort,outPort,apart]

noncomputable def stage (M : Machine) (q : W) (l : ℕ) :=
  (MultiTapePTM.ofDeterministic (loadTM (inPort M)) : MultiTapePTM _ Bool Bool (Fin 1)).seq
    ((liftOps (ops' := 1) (machPhase M (mEmb M))).seq ((tailPTM q l).extendTapes (pEmb M)))
def clock (M : Machine) (q : W) (l L : ℕ) := (2*L+2)+(machTime M+tailTime q l M.time)
noncomputable def machine (M : Machine) (q : W) (l L : ℕ) : Machine 1 :=
  @Machine.ofPTMOps 1 _ _ (Fintype.ofFinite _) (stage M q l) (clock M q l L)

private theorem load (M : Machine) (x : W) (L : ℕ) (hL : x.length≤L) :
    (MultiTapePTM.ofDeterministic (loadTM (inPort M)) : MultiTapePTM _ Bool Bool (Fin 1)).RunsWords x
    (fun _ => []) [] (2*L+2) (pure ()) (fun _ => inputStore (inPort M) x) (fun _ => []) := by
  refine MultiTapePTM.RunsWords.mono (time := 2*x.length+2) ?_ (by omega)
  intro τ O u cfg ht hb
  change cfg.tapes = wordsCfg x (some (loadTM (inPort M)).q₀) (fun _ => []) [] at ht
  have hl := loadTM_runFrom (inPort M) x (fun _ => []) rfl []
  rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic,ht,hl]
  simp only [ProbOracleComp.runWith_pure,PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff,forall_eq,true_and]
  exact ⟨rfl,hb⟩

private theorem emitted {S : Type} {n : ℕ} (tm : MultiTapePTM n Bool S (Fin 1)) (x : W) (t : ℕ)
    {α : Type} (F : ProbOracleComp (fun _ : Fin 1 × W => W) α) (ws : α → Store n) (emit : α → W)
    (h : tm.RunsWords x (fun _ => []) [] t F ws emit) {τ : Type}
    (O : Fin 1 × W → StateT τ PMF W) (u : τ) :
    ProbOracleComp.runWith O (tm.runOracle t x) u = (ProbOracleComp.runWith O F u).map (Prod.map emit id) := by
  have hs := (h τ O u (tm.initialConfig x) (Cfg.init_eq_wordsCfg tm.initial x) (fun _ => rfl)).1
  have he := congrArg (PMF.map (fun p => (p.1.output,p.2))) hs
  rw [MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map]
  simpa only [PMF.map_comp,Function.comp_def,List.nil_append,wordsCfg,Prod.map_def,id_eq] using he

theorem run_machine (M : Machine) (q x : W) (l L : ℕ) (hx : x.length≤L) {τ : Type}
    (O : Fin 1 × W → StateT τ PMF W) (u : τ) :
    (machine M q l L).runWith O x u = (M.run x).bind fun w =>
      (O (0,q) u).map fun r => ([decide (w=r.1.take l)],r.2) := by
  let s := inputStore (inPort M) x
  have h := runsWords_machPhase M (mEmb M) s (by
    intro i hi; simp [s,inputStore,inPort,hi]) x []
  have h' := runsWords_liftOps (ops' := 1) _ h
  change (liftOps (ops' := 1) (machPhase M (mEmb M))).RunsWords x s [] _ (sampleRun M (s (inPort M)))
    (saved M x) (fun _ => []) at h'
  have hs : s (inPort M)=x := Function.update_self ..
  rw [hs] at h'
  let remaining (w v : W) : Store (mTapes M+8) := fun j =>
    (partialInv (pEmb M) j).elim (saved M x w j) (NMAC.ComparePhase.result (replied w q l v) 0 (ports tOut) 7)
  have pair := h'.seq_bind (prog₂ := fun _ => List.take l <$> ProbOracleComp.query (0,q)) (ws₂ := remaining)
    (emit₂ := fun w v => [decide (w=v)]) (fun a b hab => by
      have ht := congrArg (fun z : Store (mTapes M+8) × W => z.1 (outPort M)) hab
      simpa only [saved,Function.update_self] using ht) (fun w τ O s t hw => by
      have ht := length_le_of_sampleRun M O s x w t hw
      have htail := runs_tail w q l M.time ht x ([]++[])
      rw [← layout M x w] at htail
      exact htail.extendTapes (pEmb M))
  have hfull := (load M x L hx).seq_pure_left pair
  rw [machine,@Machine.runWith_ofPTMOps _ _ _ _ (Fintype.ofFinite _) (stage M q l),stage,clock,emitted _ _ _ _ _ _ hfull]
  simp [ProbOracleComp.runWith_bind,runWith_sampleRun,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map_def]

end Foundations.PKE.ComparisonProbe
