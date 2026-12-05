import Definitions.Def_Foundations_GQMachineRewind
import Definitions.Def_Foundations_SigmaAcceptedRewind

/-! # GQ security with aborting transcript machines
Only successful outputs contribute to the challenge atom hypothesis. The
compiled inverter and its successful RSA witness predicate are unchanged. -/
namespace Foundations.GQMachineRewind
open SigabaNeo Cslib Turing MultiTapeMachine GQTape GQCheckedFork SigabaNeo.Lattices.Algo SigmaMachineRewind
open scoped ENNReal

theorem accepted_security {k m : ℕ} (N : MultiTapePTM k Bool (Fin m)) (stop : Fin m → Bool) (T w n e y : ℕ)
    [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (hit : ∀ s∈(first N stop T (toBits w y)).support,∀ c,
      ((rest N (toBits w y) s).map (SigmaAcceptedRewind.visible (challenge e hp) (ok w n e y)) (some c)).toReal ≤ 1/e)
    (fixed : ∀ s∈(first N stop T (toBits w y)).support,∀ a∈(rest N (toBits w y) s).support,
      ∀ b∈(rest N (toBits w y) s).support,ok w n e y a=true → ok w n e y b=true → value a 1=value b 1) :
    let x := toBits w y
    let ε := (((Machine.ofPTM N T).run x).map (ok w n e y) true).toReal
    ε^2-(1/e)*ε ≤ (((attack N stop T (finish w n e)).run x).map (root w n e y) true).toReal := by
  letI : NeZero e := ⟨hp.ne_zero⟩
  apply SigmaAcceptedRewind.reduction _ _ N stop T _ _ _ (1/e) (by simp [one_div]) hit
  intro s hs a ha b hb oa ob diff
  exact extract w n e y hn hw he hp a b oa ob (fixed s hs a ha b hb oa ob) diff
end Foundations.GQMachineRewind
