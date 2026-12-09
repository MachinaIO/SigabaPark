import Definitions.Def_Foundations_PRG
import SigabaNeoStd.Machines.Inline.Routine
import SigabaNeoStd.Machines.Inline.OfPTMOps

open SigabaNeo Foundations Cslib Turing MultiTapeMachine

/-- A machine whose transitions ignore the coin runs to a point mass, from every configuration. -/
theorem det_runWith_pure {k : ℕ} {S : Type} {input : List Bool}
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

theorem solution (p : PRG.Params) (g : Impl PRG.sig) (s : List Bool) :
    ∃ r : List Bool, PRG.gen p g s = PMF.pure r := by
  have hdet : (g.machine PRG.Alg.gen).Deterministic := g.deterministic PRG.Alg.gen rfl
  set A := g.machine PRG.Alg.gen with hA
  set x := encodeTuple (PRG.paramsWord p :: [s])
  let O : Fin 0 × List Bool → StateT Unit PMF (List Bool) := fun e => e.1.elim0
  obtain ⟨c, hc⟩ := det_runWith_pure A.machine hdet O A.time (A.machine.initialConfig x)
  have hrun : A.run x = PMF.pure c.tapes.output := by
    rw [Machine.run_eq_runWith A O x (), Machine.runWith, MultiTapePTM.runOracle_eq_map,
      ProbOracleComp.runWith_map, hc]
    simp
  refine ⟨((decodeTuple (PRG.sig PRG.Alg.gen).outputs.length c.tapes.output).getD 0 []), ?_⟩
  unfold PRG.gen out1 Impl.run
  rw [← hA, hrun]
  simp
