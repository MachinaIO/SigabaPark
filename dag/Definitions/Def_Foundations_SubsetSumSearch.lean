import Definitions.Def_Foundations_SubsetSumDecoder
import SigabaNeoStd.Machines.Compose.Law
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape

/-! A bounded machine observing encoded public subset-sum instances supplies
the parity decoder with a reusable coin tape exactly as long as its clock. -/
namespace Foundations.SubsetSumSearch
open SigabaNeo SigabaNeo.Compose Cslib Cslib.Probability.PMF Turing Turing.MultiTapeMachine
open SubsetSumProjection SubsetSumDecoder
open scoped BigOperators

theorem replay {n q : ℕ} [NeZero q] (A : Machine) (enc : Instance n q → List Bool) :
    ∃ D : BitString A.time → Instance n q → Bool, ∀ v,
      observe (uniformOfFintype (BitString A.time)) D v = (A.run (enc v)).map (fun w => decide (w=[true])) := by
  classical
  have point (x : List Bool) (bits : List Bool) (cfg : Config _ Bool _ (Fin 0) x) :
      ∃ c, A.machine.runConfigFromCoins noQ bits cfg = pure c := by
    induction bits generalizing cfg with
    | nil => exact ⟨_,rfl⟩
    | cons b bits ih =>
      have step : ∃ c, A.machine.runConfigFrom (spec := unifSpec) (pure b) noQ 1 cfg = pure c := by
        cases hs : cfg.tapes.state with
        | none => simp [MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,MultiTapeMachine.step,hs]
        | some st =>
          simp only [MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,MultiTapeMachine.step,hs,map_pure,pure_bind]
          cases A.machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols b with
          | step action symbol move => exact ⟨_,rfl⟩
          | query o _ => exact o.elim0
      obtain ⟨c,hc⟩ := step
      rw [MultiTapePTM.runConfigFromCoins_cons,hc,pure_bind]
      exact ih c
  choose finalConfig hfinal using fun v bits => point (enc v) bits (A.machine.initialConfig (enc v))
  refine ⟨fun u v => decide ((finalConfig v (List.ofFn u)).tapes.output=[true]),?_⟩
  intro v
  symm
  rw [Machine.run_eq_law,PMF.map_comp,law,ProbComp.eval,
    MultiTapePTM.interpret_runConfigFrom_eq_coins _ _ _ _ (ProbComp.eval_uniform Bool)]
  change PMF.map _ ((BitString.uniformList A.time).bind fun bits =>
    OracleComp.interpret ProbComp.unifOracle (A.machine.runConfigFromCoins noQ bits (A.machine.initialConfig (enc v)))) = _
  simp_rw [hfinal]
  simp only [OracleComp.interpret_pure,Probability.PMF.monad_pure_eq_pure,PMF.bind_pure_comp]
  change PMF.map _ (PMF.map _ ((uniformOfFintype (BitString A.time)).map List.ofFn)) = _
  rw [PMF.map_comp,PMF.map_comp]
  rfl

theorem mass {α : Type} (A : Machine) (enc : α → List Bool) (μ : PMF α)
    (O : α → PMF Bool) (hO : ∀ v, O v = (A.run (enc v)).map (fun w => decide (w=[true]))) :
    ((μ.bind O) true).toReal = A.acceptProb (μ.map enc) := by
  have e : μ.bind O = ((μ.map enc).bind A.run).map (fun w => decide (w=[true])) := by
    simp only [PMF.bind_map,PMF.map_bind,Function.comp_def]
    exact congrArg μ.bind (funext hO)
  rw [e,Machine.acceptProb]
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply,← PMF.toOuterMeasure_apply_singleton]
  congr 2
  ext w
  simp

theorem reduce {n q : ℕ} [NeZero q] [Fact q.Prime] (hq : 2*n+1<q)
    (enc : Instance n q → List Bool) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k : ℕ) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    ∃ D : BitString A.time → Instance n q → Bool,
      (∀ v, observe (uniformOfFintype (BitString A.time)) D v =
        (A.run (enc v)).map (fun w => decide (w=[true]))) ∧
      (|A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc)|/(2*(n+1))-δ)/8 ≤
        𝔼 a : Weights n q, success (uniformOfFintype (BitString A.time)) D k a := by
  intro real ideal
  obtain ⟨D,hD⟩ := replay A enc
  let ρ := uniformOfFintype (BitString A.time)
  have ee : gap ρ D = A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc) := by
    have h := mass A enc real (observe ρ D) hD
    rw [show real=(uniformOfFintype (BitString n)).bind (planted (q := q)) from rfl,PMF.bind_bind,
      toReal_uniformOfFintype_bind_apply] at h
    unfold gap
    rw [h,mass A enc ideal (observe ρ D) hD]
  exact ⟨D,hD,ee ▸ inversion hq ρ D δ hδ k hk hsize⟩

end Foundations.SubsetSumSearch
