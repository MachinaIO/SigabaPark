import Definitions.Def_Foundations_KDF
import SigabaNeoStd.Machines.Inline.Routine
import SigabaNeoStd.Machines.Inline.OfPTMOps

open SigabaNeo Foundations Cslib Turing MultiTapeMachine

/-- A machine whose transitions ignore the coin runs to a point mass, from every configuration. -/
theorem det_runWith_pure' {k : ℕ} {S : Type} {input : List Bool}
    (M : MultiTapePTM k Bool S (Fin 0))
    (hM : ∀ q a w o, M.tr q a w o true = M.tr q a w o false)
    (oracle : Fin 0 × List Bool → StateT Unit PMF (List Bool)) :
    ∀ (n : ℕ) (cfg : Config k Bool S (Fin 0) input),
      ∃ c', ProbOracleComp.runWith oracle (M.runOracleConfigFrom n cfg) () =
        PMF.pure (c', ()) := by
  intro n
  induction n with
  | zero => intro cfg; exact ⟨cfg, law_zero M oracle cfg ()⟩
  | succ n ih =>
    intro cfg
    rcases hq : cfg.tapes.state with _ | q
    · exact ⟨cfg, law_halted M oracle _ cfg () hq⟩
    · rw [law_succ_live M oracle n cfg () hq]
      have hc : (fun bit => stepLaw M oracle n cfg ()
          (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit)) =
          fun _ => stepLaw M oracle n cfg ()
            (M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false) := by
        funext bit
        cases bit
        · rfl
        · rw [hM]
      rw [hc, PMF.bind_const]
      cases M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
      | step action symbol move => exact ih _
      | query op next => exact op.elim0

theorem solution (p : KDF.Params) (h : Impl KDF.sig) (x y : List Bool) :
    ∃ z : List Bool, KDF.eval p h x y = PMF.pure z := by
  have hdet : (h.machine KDF.Alg.eval).Deterministic :=
    h.deterministic KDF.Alg.eval rfl
  set A := h.machine KDF.Alg.eval with hA
  set w := encodeTuple (KDF.paramsWord p :: [x, y])
  let O : Fin 0 × List Bool → StateT Unit PMF (List Bool) := fun e => e.1.elim0
  obtain ⟨c, hc⟩ := det_runWith_pure' A.machine hdet O A.time (A.machine.initialConfig w)
  have hrun : A.run w = PMF.pure c.tapes.output := by
    rw [Machine.run_eq_runWith A O w (), Machine.runWith, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, hc]
    simp
  refine ⟨((decodeTuple (KDF.sig KDF.Alg.eval).outputs.length c.tapes.output).getD 0 []), ?_⟩
  unfold KDF.eval out1 Impl.run
  rw [← hA, hrun]
  simp
