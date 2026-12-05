import Definitions.Def_Foundations_IDTerminalState
/-! # Tape implementation of the fifth, terminal register-read request
The final handler has no external call. It reads the bank and chronology
from the same saved tape word used by all four ordinary handlers. -/
namespace Foundations.IDTerminalPorts
open SigabaNeo Cslib IDHostCircuit MerkleBounds IDNormalizedPorts IDCheckedRegisters
structure Arg where
  N : ℕ
  L : ℕ
def size (i : Arg) := i.N+i.L
abbrev input : Input Arg size where
  D := fun i => {w : W // w.length≤ i.N}
  word := fun _ v => v.val
  cap := Arg.N
  fits := fun _ v => v.property
  poly := linear (by intro i;unfold size;omega)
noncomputable def read : Wire input :=
  let st := ((root input).atField 0).atField 1
  let w := st.atField 1
  let clipped := w.feed (fun i => ⟨GlueP.truncMP i.L,_,GlueP.cost_truncMP _⟩)
    (fun i v => IDTerminalState.cut i.L (w.value i v)) (fun i _ => GlueP.run_truncMP i.L _) (by
      have l : Poly size Arg.L := linear (by intro i;unfold size;omega)
      exact (const _).mul ((((const 3).mul l).add (const 6)).pow 2))
  clipped.pair st
set_option maxHeartbeats 600000 in
set_option maxRecDepth 3000 in
theorem read_run (i : Arg) (q vk : W) {r h : ℕ} (s : IDSessionResume.State r h)
    (cap : (IDContinuationRun.packed q (store vk s) []).length≤ i.N) :
    (read.gate i).M.run (IDContinuationRun.packed q (store vk s) [])=PMF.pure
      (encodeTuple [IDTerminalState.cut i.L (IDResumeRegisters.word s),store vk s]) := by
  let x : input.D i := ⟨_,cap⟩
  have hr := read.run i x
  change (read.gate i).M.run (IDContinuationRun.packed q (store vk s) [])=PMF.pure (read.value i x) at hr
  rw [hr]
  apply congrArg PMF.pure
  have e : (root input).value i x=IDContinuationRun.packed q (store vk s) [] := rfl
  change encodeTuple [IDTerminalState.cut i.L (((((root input).atField 0).atField 1).atField 1).value i x),
    (((root input).atField 0).atField 1).value i x]=_
  simp [value_at,e,IDContinuationRun.packed,store,nth_tuple,List.getD]
noncomputable def D (k : Config) (ch : Fin 5) : Machine :=
  Fin.lastCases (GlueP.wordMP []) (pre k) ch
noncomputable def P (k : Config) (L : ℕ) (ch : Fin 5) : Machine :=
  Fin.lastCases ((read.gate ⟨N k,L⟩).M) (post k) ch
noncomputable def family (k : Config) (L : ℕ) : IDWholeRelay.Ports 5 1 :=
  let base := pre k 0
  ⟨IDCarrier.scan base (IDCarrier.all (D k) (P k L)),D k,P k L,
    IDCarrier.preFit base (D k) (P k L),IDCarrier.postFit base (D k) (P k L),fun _ => 0,k.h,stateSize k⟩
def room (k : Config) := IDRegisterWidth.cap k.r k.h k.T k.U
noncomputable def wide (k : Config) (A : Machine 4) := {k with T:=k.T+(IDTerminalState.driver A (room k)).time}
noncomputable def machine (k : Config) (A : Machine 4) (vk : W) (ts : List W) :=
  let a := wide k A
  IDWholeRelay.wrapper (family a (room k)) (IDTerminalState.driver A (room k))
    (store vk (IDSessionResume.initial k.r k.h ts)) (IDNormalizedWrapper.L a+room k)
end Foundations.IDTerminalPorts
