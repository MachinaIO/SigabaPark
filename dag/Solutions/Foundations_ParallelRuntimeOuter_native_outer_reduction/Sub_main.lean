import Definitions.Def_Foundations_ParallelRuntimeOuter

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto PrefixCBCExpansion HashComposeMachineView
open WordHashEncoder (Domain)
open Foundations.ParallelRuntimeOuter

theorem solution {w n L : ℕ} (hw : 0<w) (p k : ℕ) (H : Machine) (f : Block w → Block n)
    (hf : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y)))) (A : Machine 1) (x : W)
    (g : Block n → Block n) :
    let c := WordHashEncoder.source (lens w L) (⟨PRF.funWord,fun _ _ h => by
      simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) h⟩ : Block n ↪ W)
    let d := CBCFixedView.codec n n
    let P := evaluator w n p k L A.time H
    let B := KeyedMachineRelay.reduction P A (n+1) n
    B.cost≤KeyedMachineRelay.overhead P A.time (n+1) n*A.cost ∧
    output c A x (g ∘ hash hw p k f)=output d B x g := by
  exact Foundations.ParallelRuntimeOuter.reduction hw p k H f hf A x g
