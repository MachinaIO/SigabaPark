import SigabaNeoStd.Machines.Compose.Law
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import Cslib.Foundations.Data.BitString
import Mathlib.Tactic

/-! # Finite fair coins and perfect transcript simulation at order three -/
namespace Foundations.LinearSigma
open SigabaNeo SigabaNeo.Compose Cslib Turing Turing.MultiTapeMachine
open scoped ENNReal

theorem finite_clock_obstruction (M : Machine) (input : List Bool) (decode : List Bool → Fin 3) :
    let μ := (M.run input).map decode
    μ ≠ Probability.PMF.uniformOfFintype (Fin 3) ∧
      ¬ ∃ simulator : PMF (Fin 3), ∀ w : Fin 3, μ.map (· + w) = simulator := by
  classical
  dsimp only
  have noUniform : (M.run input).map decode ≠ Probability.PMF.uniformOfFintype (Fin 3) := by
    let initial := M.machine.initialConfig input
    have step (cfg : Config _ Bool _ (Fin 0) input) (bit : Bool) :
        ∃ c, M.machine.runConfigFrom (spec := unifSpec) (pure bit) noQ 1 cfg = pure c := by
      cases hs : cfg.tapes.state with
      | none =>
        simp [MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,MultiTapeMachine.step,hs]
      | some st =>
        simp only [MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,MultiTapeMachine.step,hs,map_pure,pure_bind]
        cases M.machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit with
        | step action symbol move => exact ⟨_,rfl⟩
        | query o _ => exact o.elim0
    have replay (coins : List Bool) (cfg : Config _ Bool _ (Fin 0) input) :
        ∃ c, M.machine.runConfigFromCoins noQ coins cfg = pure c := by
      induction coins generalizing cfg with
      | nil => exact ⟨_,rfl⟩
      | cons bit coins ih =>
        obtain ⟨c,hc⟩ := step cfg bit
        rw [MultiTapePTM.runConfigFromCoins_cons,hc,pure_bind]
        exact ih c
    choose f hf using fun coins => replay coins initial
    let g (u : BitString M.time) := decode (f (List.ofFn u)).tapes.output
    have run : (M.run input).map decode = (Probability.PMF.uniformOfFintype (BitString M.time)).map g := by
      rw [Machine.run_eq_law,PMF.map_comp,law,ProbComp.eval,
        MultiTapePTM.interpret_runConfigFrom_eq_coins _ _ _ _ (ProbComp.eval_uniform Bool)]
      change PMF.map _ ((BitString.uniformList M.time).bind fun coins =>
        OracleComp.interpret ProbComp.unifOracle (M.machine.runConfigFromCoins noQ coins initial)) = _
      simp_rw [hf]
      simp only [OracleComp.interpret_pure,Probability.PMF.monad_pure_eq_pure,PMF.bind_pure_comp]
      change PMF.map _ (PMF.map _ ((Probability.PMF.uniformOfFintype (BitString M.time)).map List.ofFn)) = _
      rw [PMF.map_comp,PMF.map_comp]
      rfl
    intro eq
    rw [run] at eq
    have prob := congrArg (fun p : PMF (Fin 3) => (p 0).toReal) eq
    let a := (Finset.univ.filter (fun u : BitString M.time => 0 = g u)).card
    have mass : (a : ℝ) * ((2:ℝ)^M.time)⁻¹ = (3:ℝ)⁻¹ := by
      simpa [PMF.map_apply,tsum_fintype,← Finset.sum_filter,a,BitString] using prob
    have natEq : a*3 = 2^M.time := by
      exact_mod_cast (show (a:ℝ)*3 = (2:ℝ)^M.time by field_simp at mass; linarith)
    have dvd : 3 ∣ 2^M.time := ⟨a,by rw [← natEq,Nat.mul_comm]⟩
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)
  refine ⟨noUniform,?_⟩
  rintro ⟨simulator,h⟩
  let μ := (M.run input).map decode
  let U := Probability.PMF.uniformOfFintype (Fin 3)
  have h0 : μ = simulator := by
    have hh := h 0
    simp only [add_zero] at hh
    exact (PMF.map_id μ).symm.trans hh
  have mix : (U.bind fun w => μ.map (· + w)) = simulator := by
    simp only [μ,h,PMF.bind_const]
  have hu (a : Fin 3) : U.map (a + ·) = U := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft a)
  simp_rw [← PMF.bind_pure_comp] at mix
  rw [PMF.bind_comm] at mix
  change (μ.bind fun a => U.map (a + ·)) = simulator at mix
  simp only [hu,PMF.bind_const] at mix
  exact noUniform (h0.trans mix.symm)

end Foundations.LinearSigma
