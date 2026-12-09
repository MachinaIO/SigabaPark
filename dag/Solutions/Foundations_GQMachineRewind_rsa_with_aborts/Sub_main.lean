import Definitions.Def_Foundations_GQAcceptedRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.GQMachineRewind Foundations.GQCheckedFork SigabaNeo.Lattices.Algo

/-- RSA inversion from accepted challenge atoms, allowing any outputs when the attempt fails. -/
theorem solution {k m : ℕ} (N : MultiTapePTM k Bool (Fin m)) (stop : Fin m → Bool) (T w n e y : ℕ)
    [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (hit : ∀ s∈(first N stop T (toBits w y)).support,∀ c,
      ((rest N (toBits w y) s).map (SigmaAcceptedRewind.visible (challenge e hp) (ok w n e y)) (some c)).toReal ≤ 1/e)
    (fixed : ∀ s∈(first N stop T (toBits w y)).support,∀ a∈(rest N (toBits w y) s).support,
      ∀ b∈(rest N (toBits w y) s).support,ok w n e y a=true → ok w n e y b=true → value a 1=value b 1) :
    let x := toBits w y
    let ε := (((Machine.ofPTM N T).run x).map (ok w n e y) true).toReal
    ε^2-(1/e)*ε ≤ (((attack N stop T (finish w n e)).run x).map (root w n e y) true).toReal := by
  exact Foundations.GQMachineRewind.accepted_security N stop T w n e y hn hw he hp hit fixed
