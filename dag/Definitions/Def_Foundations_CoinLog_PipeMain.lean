import Definitions.Def_Foundations_CoinLog_PipeRun

/-!
# The two-pass pipeline machine: output law

* `run_pipeM`: the output law of `pipeM N stop T` through the laws of the two passes;
* **`run_pipeM_twoPassC`**: `(pipeM N stop T).run x` is the law of
  `encodeTuple [o₁, o₂]` for `(c₁, c₂) ← CoinLog.twoPassC N stop T (N.initialConfig x)`,
  `o_i` the output tape of `c_i`.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose SigabaNeo.Compose.DigitPrep Cslib Turing MultiTapeMachine

variable {k n : ℕ} {x : List Bool}

variable (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)

/-- A run that halts at `t` stays put at every later step. -/
theorem law_of_runs {m : ℕ} {S : Type} {M : MultiTapePTM m Bool S (Fin 0)}
    {c c' : Config m Bool S (Fin 0) x} {t n' : ℕ} (h : Runs M c t c') (hh : c'.tapes.state = none)
    (hn : t ≤ n') : law M n' c = PMF.pure c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [law_add, h.2, PMF.pure_bind, law_halted _ _ _ hh]

theorem stage_J (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (g : Config (k + 1) Bool (Fin n) (Fin 0) x) (hf : f.tapes.output.length ≤ T)
    (hg : g.tapes.output.length ≤ T) (n' : ℕ) (hn : tJB T ≤ n') :
    (law (jTM k) n' (Sequential.start (jTM k) (bF T f (shiftCfg (dF2 T f) g)))).map
      (fun c => c.tapes.output) = PMF.pure (encodeTuple [f.tapes.output, g.tapes.output]) := by
  obtain ⟨tJ, htJ, hJ⟩ := runs_emit T f (shiftCfg (dF2 T f) g)
  simp only [shiftCfg_output] at htJ hJ
  rw [law_of_runs hJ rfl (by unfold tJB at hn; omega), PMF.pure_map]
  rfl

theorem stage_BJ (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (hf : f.tapes.output.length ≤ T) (n' : ℕ) (hn : tJB T ≤ n') :
    (law ((BB N).seq (jTM k)) ((2 * T + 1) + n') (Sequential.start ((BB N).seq (jTM k))
        (eFin T f))).map (fun c => c.tapes.output) =
      (law (toF0 (CoinLog.replPTM N)) T (c2 N f)).map fun g =>
        encodeTuple [f.tapes.output, g.tapes.output] := by
  rw [start_seq, start_BB, law_seq_exact _ _ _ _ _ (exact_BB N T f), law_BB, PMF.bind_map,
    PMF.map_bind, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  have hgo := Compose.length_output_of_mem_law _ _ _ _ hg
  simp only [c2_output, List.length_nil, zero_add] at hgo
  simp only [Function.comp_apply, PMF.map_comp]
  rw [← stage_J T f g hf hgo n' hn]
  rfl

theorem stage_EBJ (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (hf : f ∈ (law (toF0 (CoinLog.logPTM N stop)) T (c1 N x)).support) :
    (law ((eTM k).seq ((BB N).seq (jTM k))) (tEB T + ((2 * T + 1) + tJB T))
        (Sequential.start ((eTM k).seq ((BB N).seq (jTM k))) (aF T f))).map
        (fun c => c.tapes.output) =
      (law (toF0 (CoinLog.replPTM N)) T (c2 N f)).map fun g =>
        encodeTuple [f.tapes.output, g.tapes.output] := by
  obtain ⟨-, -, -, -, -, -, -, hfo⟩ := pass1_support N stop T f hf
  obtain ⟨tE, htE, hE⟩ := runs_reset N stop T f hf
  rw [show tEB T + ((2 * T + 1) + tJB T) = tE + ((2 * T + 1) + (tJB T + (tEB T - tE))) by omega,
    start_seq, law_seq_exact _ _ _ _ _ hE.1, hE.2, PMF.pure_bind, PMF.map_comp]
  rw [← stage_BJ N T f hfo (tJB T + (tEB T - tE)) (by omega)]
  rfl

/-- **The output law of the pipeline**, through the laws of the two passes. -/
theorem run_pipeM :
    (pipeM N stop T).run x =
      (law (toF0 (CoinLog.logPTM N stop)) T (c1 N x)).bind fun f =>
        (law (toF0 (CoinLog.replPTM N)) T (c2 N f)).map fun g =>
          encodeTuple [f.tapes.output, g.tapes.output] := by
  have hinit : (pipePTM N stop T).initialConfig x =
      Sequential.left ((AA N stop).seq ((eTM k).seq ((BB N).seq (jTM k))))
        ((PP k T).initialConfig x) :=
    Config.ext rfl (funext fun o => o.elim0)
  have hrunsP : Runs (PP k T) ((PP k T).initialConfig x) (dprepTime k T) (dE k T x) := by
    rw [PP, MultiTapeMachine.initialConfig_extendTapes]
    exact runs_extendTapes _ _ _ (runs_dprep _ _ x)
  rw [pipeM, Machine.run_ofPTMOps', hinit, pipeTime, pipePTM, law_seq_exact _ _ _ _ _ hrunsP.1,
    hrunsP.2, PMF.pure_bind, start_seq, start_AA, law_seq_exact _ _ _ _ _ (exact_AA N stop T),
    law_AA, PMF.bind_map, PMF.map_bind]
  try rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro f hf
  simp only [Function.comp_apply, PMF.map_comp]
  rw [← stage_EBJ N stop T f hf]
  rfl

/-- **The output law of the pipeline**, through `CoinLog.twoPassC`. -/
theorem run_pipeM_twoPassC :
    (pipeM N stop T).run x =
      (CoinLog.twoPassC N stop T (N.initialConfig x)).map fun cc =>
        encodeTuple [cc.1.tapes.output, cc.2.tapes.output] := by
  rw [run_pipeM, CoinLog.twoPassC, PMF.map_bind, c1, law_toF0, PMF.bind_map]
  congr 1
  funext c₁
  simp only [Function.comp_apply]
  rw [show c2 N (cf0 c₁) = cf0 (CoinLog.configR (N.initialConfig x)
      (c₁.tapes.workTapes (Fin.last k)) 0) from rfl, law_toF0, PMF.map_comp, PMF.map_comp]
  rfl

end Pipe
end Foundations
