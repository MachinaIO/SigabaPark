import Definitions.Def_Foundations_CoinLog_PipeCost
import Definitions.Def_Foundations_CoinLog_StopRun
import CslibFrontier.Probability.Rewinding

/-! # Identification rewinding on a clocked fair-coin tape machine
Boneh–Shoup, Lemma 19.2 and Theorem 19.14. A marked source state starts the
challenge. Source outputs are transcript packets, and a supplied machine
consumes two framed outputs and returns a candidate witness. The local
challenge law may depend on the stopped configuration. -/
namespace Foundations.SigmaMachineRewind
open SigabaNeo Cslib Turing MultiTapeMachine MultiTapePTM
open scoped ENNReal
abbrev W := List Bool
variable {k n : ℕ} (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) (x : W)
abbrev Snap (k n : ℕ) (x : W) := Config k Bool (Fin n) Empty x × ℕ
noncomputable def first := CoinLog.stopRun N stop T (N.initialConfig x)
noncomputable def rest (s : Snap k n x) :=
  (CoinLog.contLaw N s.2 s.1).map fun c => c.tapes.output
noncomputable def attack (F : Machine) := (Pipe.pipeM N stop T).andThenLin F

theorem cost (F : Machine) : (attack N stop T F).cost ≤
    (500000*101000000)*(Machine.ofPTM N T).cost*F.cost := by
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  have h := Pipe.cost_pipeM_le N stop T
  calc 500000*(Pipe.pipeM N stop T).cost*F.cost ≤ 500000*(101000000*(Machine.ofPTM N T).cost)*F.cost := by gcongr
       _ = _ := by ring

theorem run (F : Machine) :
    (attack N stop T F).run x=(first N stop T x).bind fun s =>
      (rest N x s).bind fun a => (rest N x s).bind fun b => F.run (encodeTuple [a,b]) := by
  rw [attack,Machine.run_andThenLin,Pipe.run_pipeM_twoPassC,CoinLog.twoPassC_eq_stopRun]
  simp only [first,rest,CoinLog.pairLaw,PMF.bind_map,PMF.bind_bind]
  rfl

theorem fixed_map {A B : Type} (μ : PMF A) (b : B) : μ.map (fun _ => b)=PMF.pure b := PMF.map_const ..

theorem marginal : (first N stop T x).bind (rest N x)=(Machine.ofPTM N T).run x := by
  let cfg := N.initialConfig x
  let D := CoinLog.twoPassC N stop T cfg
  have a : D.map (fun p => p.1.tapes.output)=(first N stop T x).bind (rest N x) := by
    rw [show D= _ from CoinLog.twoPassC_eq_stopRun N stop T cfg]
    simp only [CoinLog.pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,fixed_map]
    rfl
  rw [←a]
  simp only [D,CoinLog.twoPassC,CoinLog.eval_logPTM,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,fixed_map,CoinLog.projL_config]
  rw [Machine.run_ofPTM,MultiTapePTM.runClosed_eq_map,ProbComp.eval_map,eval_runClosedConfigFrom_eq_map_coins,PMF.map_comp]
  rfl

theorem mono_bind {A : Type} (D : PMF A) (f g : A → PMF Bool)
    (h : ∀ a∈D.support,f a true ≤ g a true) : D.bind f true ≤ D.bind g true := by
  simp only [PMF.bind_apply]
  apply tsum_le_tsum
  intro a
  by_cases ha : a∈D.support
  · exact mul_le_mul_right (h a ha) _
  · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]

theorem security {C : Type} [Finite C] [DecidableEq C] (F : Machine) (ok witness : W → Bool)
    (ch : Snap k n x → PMF C) (ans : Snap k n x → C → PMF W) (κ : ℝ)
    (atom : ∀ s∈(first N stop T x).support,∀ c,(ch s c).toReal ≤ κ)
    (split : ∀ s∈(first N stop T x).support,rest N x s=(ch s).bind (ans s))
    (extract : ∀ s∈(first N stop T x).support,∀ c∈(ch s).support,∀ d∈(ch s).support,
      ∀ a∈(ans s c).support,∀ b∈(ans s d).support,
      ok a=true → ok b=true → c≠d → ((F.run (encodeTuple [a,b])).map witness) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map witness true).toReal := by
  let firstLaw := first N stop T x
  have E : Probability.Rewinding.once firstLaw ch ans (fun _ _ => ok)=((Machine.ofPTM N T).run x).map ok := by
    rw [←marginal N stop T x,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro s hs
    rw [split s hs,PMF.map_bind]
    rfl
  have h := Probability.Rewinding.sq_sub_mul_le_twice firstLaw ch ans (fun _ _ => ok) atom
  rw [E] at h
  apply h.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  rw [run,PMF.map_bind]
  apply mono_bind
  intro s hs
  rw [split s hs]
  simp only [PMF.map_bind,PMF.bind_bind]
  apply mono_bind
  intro c hc
  rw [PMF.bind_comm (ans s c) (ch s)]
  apply mono_bind
  intro d hd
  apply mono_bind
  intro a ha
  apply mono_bind
  intro b hb
  by_cases good : ok a=true ∧ ok b=true ∧ c≠d
  · rw [extract s hs c hc d hd a ha b hb good.1 good.2.1 good.2.2]
    exact PMF.coe_le_one _ _
  · have no : (ok a && ok b && c != d)=false := by simpa using good
    simp [no]
end Foundations.SigmaMachineRewind
