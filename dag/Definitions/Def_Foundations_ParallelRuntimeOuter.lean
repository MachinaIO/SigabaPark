import Definitions.Def_Foundations_ParallelRuntimeTag
import Definitions.Def_Foundations_ECBCMixedWire

/-! Native outer-oracle reduction for runtime PMAC messages at a fixed mask and inner key. -/
namespace Foundations.ParallelRuntimeOuter
open SigabaNeo Cslib Crypto PrefixCBCExpansion HashComposeMachineView
open WordHashEncoder (Domain)
abbrev lens (w L : ℕ) := CBCKeyedBlocks.lengths (2*w) L

def hash {w n L : ℕ} (hw : 0<w) (p k : ℕ) (f : Block w → Block n)
    (q : Domain (lens w L)) : Block n :=
  ((ANSIRawMachine.chunk (2*w) (by omega) q.val).map fun y =>
    f (PRF.wordFun w (ParallelOffsetCompiler.code w p k y))).sum

def code {w n L : ℕ} (hw : 0<w) (p k : ℕ) (f : Block w → Block n) (y : W) :=
  if h : y.length ∈ lens w L then PRF.funWord (hash hw p k f ⟨y,h⟩) else WordHashEncoder.bad n

noncomputable def evaluator (w n p k L T : ℕ) (H : Machine) :=
  LengthGateRelay.machine (lens w L) T (WordHashEncoder.bad n)
    (ParallelRuntimeFold.machine (2*w) n L (ParallelRuntimeTag.inner w p k H))

theorem eval {w n L : ℕ} (hw : 0<w) (p k T : ℕ) (H : Machine) (f : Block w → Block n)
    (hf : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y)))) (y : W) (hy : y.length≤T) :
    (evaluator w n p k L T H).run y=PMF.pure (code (L:=L) hw p k f y) := by
  let d := 2*w
  let M := ParallelRuntimeTag.inner w p k H
  let field := fun y => f (PRF.wordFun w (ParallelOffsetCompiler.code w p k y))
  have inner (x : W) : M.run x=PMF.pure (PRF.funWord (field x)) := by
    dsimp only [M,ParallelRuntimeTag.inner]
    rw [Machine.run_andThenLin,ParallelOffsetCompiler.eval,PMF.pure_bind,hf]
  have valid (x : W) (hx : x.length∈lens w L) : (ParallelRuntimeFold.machine d n L M).run x =
      PMF.pure (code (L:=L) hw p k f x) := by
    let q : Domain (lens w L) := ⟨x,hx⟩
    have info := CBCKeyedBlocks.info (by omega : 0<2*w) q
    have eq := ParallelRuntimeFold.fold d L (by dsimp [d];omega) M field inner _ info.2.1 info.2.2
    simpa only [info.1,code,dif_pos hx,hash,field,q,d] using eq
  have eq := LengthGateRelay.law (lens w L) T (WordHashEncoder.bad n) (ParallelRuntimeFold.machine d n L M)
    (code (L:=L) hw p k f) valid y hy
  by_cases ok : y.length∈lens w L <;> simpa [evaluator,M,d,code,ok] using eq

theorem reduction {w n L : ℕ} (hw : 0<w) (p k : ℕ) (H : Machine) (f : Block w → Block n)
    (hf : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y)))) (A : Machine 1) (x : W)
    (g : Block n → Block n) :
    let c := WordHashEncoder.source (lens w L) (⟨PRF.funWord,fun _ _ h => by
      simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) h⟩ : Block n ↪ W)
    let d := CBCFixedView.codec n n
    let P := evaluator w n p k L A.time H
    let B := KeyedMachineRelay.reduction P A (n+1) n
    B.cost≤KeyedMachineRelay.overhead P A.time (n+1) n*A.cost ∧
    output c A x (g ∘ hash hw p k f)=output d B x g := by
  dsimp only
  refine ⟨InlineFwd.cost_fwdMachine_le _ ..,?_⟩
  apply KeyedCodecRelay.forward _ _ _ (code (L:=L) hw p k f) _ _ _ _ (eval hw p k A.time H f hf)
  · intro y _
    unfold code;split <;> simp [WordHashEncoder.bad,PRF.funWord_length]
  · intro y
    by_cases h : y.length∈lens w L
    · simp [code,h,WordHashEncoder.source,WordHashEncoder.codec,CBCFixedView.codec,PRF.funWord_length,PRF.wordFun_funWord]
    · simp [code,h,WordHashEncoder.source,WordHashEncoder.codec,CBCFixedView.codec,WordHashEncoder.bad]
  · intros;rfl
  · intro z y;exact (PRF.funWord_length y).le
end Foundations.ParallelRuntimeOuter
