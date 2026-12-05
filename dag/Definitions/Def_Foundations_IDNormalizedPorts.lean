import Definitions.Def_Foundations_IDStateRouter
import Definitions.Def_Foundations_IDVerifiedTransition
import Definitions.Def_Foundations_IDCarrier
import Definitions.Def_Foundations_IDRegisterWidth
/-! # The physical normalized handler family of the four-channel adversary
Every request uses the same carrier tape block and a single external channel.
The state and input capacities are computed before the client runs. -/
namespace Foundations.IDNormalizedPorts
open SigabaNeo Cslib IDHostCircuit IDCheckedRegisters IDWholeRelay IDNormalSlot
structure Config where
  p : ID.Params
  I : Impl ID.sig
  r : ℕ
  h : ℕ
  T : ℕ
  U : ℕ
  keySize : ℕ
def stateSize (k : Config) := 2*k.keySize+2*IDRegisterWidth.cap k.r k.h k.T k.U+2
def N (k : Config) := 8*(k.T+stateSize k+k.h+1)
def cfg (k : Config) : Arg := ⟨k.p,k.I,k.r,k.h,N k⟩
noncomputable def pre (k : Config) (o : Fin 4) := IDStateRouter.decision ⟨N k,k.r⟩ o none
noncomputable def post (k : Config) (o : Fin 4) := ((IDVerifiedTransition.install o).gate (cfg k)).M
noncomputable def carrier (k : Config) := IDCarrier.scan (pre k 0) (IDCarrier.all (pre k) (post k))
noncomputable def ports (k : Config) : Ports 4 1 :=
  ⟨carrier k,pre k,post k,fun o => IDCarrier.preFit (pre k 0) (pre k) (post k) o,fun o => IDCarrier.postFit (pre k 0) (pre k) (post k) o,fun _ => 0,k.h,stateSize k⟩
theorem stateFit (k : Config) (vk : IDHostCircuit.W) (s : IDSessionResume.State k.r k.h)
    (key : vk.length≤k.keySize) (hs : IDSessionSpace.Inv k.T k.U s) : (store vk s).length≤stateSize k := by
  have := IDRegisterWidth.space _ _ _ hs
  rw [store,GGMRoutine.len_pair,stateSize];omega
theorem sourceFit (k : Config) (q vk : IDHostCircuit.W) (s : IDSessionResume.State k.r k.h)
    (key : vk.length≤k.keySize) (hs : IDSessionSpace.Inv k.T k.U s) (hq : q.length≤k.T) :
    (source q vk s).length≤N k := by
  rw [source,GGMRoutine.len_pair,N]
  have := stateFit k vk s key hs;omega
theorem payloadFit (k : Config) (q vk : IDHostCircuit.W) (s : IDSessionResume.State k.r k.h)
    (key : vk.length≤k.keySize) (hs : IDSessionSpace.Inv k.T k.U s) (hq : q.length≤k.T) (recv : Option (IDNamedFork.C k.h)) :
    (encodeTuple [source q vk s,inWord recv]).length≤N k := by
  have := stateFit k vk s key hs
  have hh : (inWord recv).length≤k.h := by cases recv <;> simp [inWord]
  simp only [source,GGMRoutine.len_pair,N];omega
theorem decision (k : Config) (q vk : IDHostCircuit.W) (s : IDSessionResume.State k.r k.h) (o : Fin 4)
    (key : vk.length≤k.keySize) (hs : IDSessionSpace.Inv k.T k.U s) (hq : q.length≤k.T) :
    (pre k o).run (source q vk s)=PMF.pure (IDRequestRoute.optionWord (IDChallengePort.request o q s.1.1.1 s.1.1.2)) :=
  IDStateRouter.execution ⟨N k,k.r⟩ o none q vk s (sourceFit k q vk s key hs hq)
theorem install (k : Config) (q vk : IDHostCircuit.W) (s : IDSessionResume.State k.r k.h) (o : Fin 4)
    (recv : Option (IDNamedFork.C k.h)) (keep : IDHostCircuit.W → IDHostCircuit.W)
    (g : IDHostCircuit.W → IDHostCircuit.W → IDHostCircuit.W → Prop) (law : IDDirectBridge.Laws k.p k.I k.h vk keep g)
    (key : vk.length≤k.keySize) (hs : IDSessionSpace.Inv k.T k.U s) (hq : q.length≤k.T) :
    (post k o).run (encodeTuple [source q vk s,inWord recv])=
      PMF.pure (let a := IDSessionResume.next g o q s (challenge recv);encodeTuple [a.1,store vk a.2]) :=
  IDVerifiedTransition.execution (cfg k) o ⟨q,vk,s,recv,keep,g,law,payloadFit k q vk s key hs hq recv⟩
end Foundations.IDNormalizedPorts
