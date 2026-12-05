import Definitions.Def_Foundations_IDMarkedResume
import Definitions.Def_Foundations_IDMarkedCoins
/-! # Installing the reply of the marked slot or a verified local transition
The marker is a unary index bounded by the number of slots. Fresh private
coins are used only by a local opening. The external reply comes from tape. -/
set_option maxHeartbeats 700000
set_option maxRecDepth 2500
namespace Foundations.IDMarkedPost
open SigabaNeo Cslib IDHostCircuit MerkleBounds IDNormalizedPorts IDCheckedRegisters
structure Job where
  k : Config
  j : Fin k.r
  N : ℕ
def size (i : Job) := i.N+i.k.r+i.k.h+(ID.paramsWord i.k.p).length+
  (i.k.I.machine ID.Alg.verify1).cost+(i.k.I.machine ID.Alg.verify2).cost
structure Data (i : Job) where
  q : W
  vk : W
  s : IDSessionResume.State i.k.r i.k.h
  recv : W
  c : IDNamedFork.C i.k.h
  keep : W → W
  g : W → W → W → Prop
  law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g
  fit : (encodeTuple [IDContinuationRun.packed q (store vk s) recv,List.ofFn c]).length≤ i.N
abbrev input : Input Job size where
  D := Data
  word := fun _ v => encodeTuple [IDContinuationRun.packed v.q (store v.vk v.s) v.recv,List.ofFn v.c]
  cap := Job.N
  fits := fun _ v => v.fit
  poly := linear (by intro i;unfold size;omega)
noncomputable def src : Wire input := ((root input).atField 0).atField 0
noncomputable def recv : Wire input := ((root input).atField 0).atField 1
noncomputable def coin : Wire input := (root input).atField 1
noncomputable def st : Wire input := (src.atField 1).atField 1
noncomputable def key : Wire input := (src.atField 1).atField 0
theorem fields (i : Job) (v : Data i) : src.value i v=source v.q v.vk v.s ∧ recv.value i v=v.recv ∧
    coin.value i v=List.ofFn v.c ∧ key.value i v=v.vk ∧ st.value i v=IDResumeRegisters.word v.s := by
  have rt : (root input).value i v=encodeTuple [IDContinuationRun.packed v.q (store v.vk v.s) v.recv,List.ofFn v.c] := rfl
  have a : src.value i v=source v.q v.vk v.s := by
    simp [src,value_at,rt,nth_tuple,List.getD,IDContinuationRun.packed,source]
  have pair : (src.atField 1).value i v=store v.vk v.s := by simp [value_at,a,source,nth_tuple,List.getD]
  refine ⟨a,?_,?_,?_,?_⟩
  · simp [recv,value_at,rt,IDContinuationRun.packed,nth_tuple,List.getD]
  · simp [coin,value_at,rt,nth_tuple,List.getD]
  · simp only [key,value_at,a,source,nth_tuple];change nth 0 (store v.vk v.s)=_;simp [store,nth_tuple,List.getD]
  · simp only [st,value_at,a,source,nth_tuple];change nth 1 (store v.vk v.s)=_;simp [store,nth_tuple,List.getD]
theorem pr : Poly size (fun i => i.k.r) := linear (by intro i;unfold size;omega)
attribute [local irreducible] src recv st key coin
noncomputable def packet : Wire input := tupleW [src.atField 0,st.atField 0,
  IDCheckedRegisters.param input (fun i => unary i.j) (pr.of_le (by intro i;simpa only [unary,List.length_replicate] using i.j.isLt.le)),st.atField 1]
noncomputable def send (ch : Fin 4) : Wire input :=
  packet.feed (fun i => (IDRequestRoute.route true ch).gate ⟨(packet.gate i).bound,i.k.r⟩)
    (fun i v => IDRequestRoute.optionWord (IDMarkedResume.request i.j ch v.q v.s)) (by
      intro i v
      obtain ⟨a,_,_,_,s⟩ := fields i v
      have e : packet.value i v=IDRequestRoute.packet v.q v.s.1.1.1 (unary i.j) v.s.1.1.2 := by
        simp [packet,tuple_value,value_at,a,s,IDCheckedRegisters.param,source,IDResumeRegisters.word,IDResumeRegisters.bank,
          nth_tuple,List.getD,IDRequestRoute.packet]
      have bound := packet.fits i v
      rw [e] at bound ⊢
      exact IDRequestRoute.execution _ true ch _ _ _ _ ⟨i.j,rfl⟩ bound) (by
      obtain ⟨K,d,F⟩ := (IDRequestRoute.route true ch).cost
      exact ((const K).mul (((packet.cost.add pr).add (const 1)).pow d)).of_le fun i => F ⟨_,i.k.r⟩)
attribute [local irreducible] packet
noncomputable def args : Wire input := src.pair coin
private theorem args_val (i : Job) (v : Data i) : args.value i v=encodeTuple [source v.q v.vk v.s,List.ofFn v.c] := by
  obtain ⟨a,_,c,_,_⟩ := fields i v
  change encodeTuple [src.value i v,coin.value i v]=_;rw [a,c]
attribute [local irreducible] args IDVerifiedTransition.install
abbrev conf (i : Job) (n : ℕ) : IDCheckedRegisters.Arg := ⟨i.k.p,i.k.I,i.k.r,i.k.h,n⟩
private theorem verify (ch : Fin 4) (i : Job) (v : Data i) :
    ((IDVerifiedTransition.install ch).gate (conf i (args.gate i).bound)).M.run (args.value i v)=
      PMF.pure (let a := IDSessionResume.next v.g ch v.q v.s v.c;encodeTuple [a.1,store v.vk a.2]) := by
  have bound := args.fits i v
  rw [args_val] at bound ⊢
  let u : IDCheckedRegisters.Data (conf i (args.gate i).bound) := ⟨v.q,v.vk,v.s,some v.c,v.keep,v.g,v.law,bound⟩
  exact IDVerifiedTransition.execution (conf i (args.gate i).bound) ch u
noncomputable def localOut (ch : Fin 4) : Wire input :=
  args.feed (fun i => (IDVerifiedTransition.install ch).gate ⟨i.k.p,i.k.I,i.k.r,i.k.h,(args.gate i).bound⟩)
    (fun _ v => let a := IDSessionResume.next v.g ch v.q v.s v.c;encodeTuple [a.1,store v.vk a.2])
    (verify ch) (by
      obtain ⟨K,d,F⟩ := (IDVerifiedTransition.install ch).cost
      have h : Poly size (fun i => i.k.h) := linear (by intro i;unfold size;omega)
      have p : Poly size (fun i => (ID.paramsWord i.k.p).length) := linear (by intro i;unfold size;omega)
      have a : Poly size (fun i => (i.k.I.machine ID.Alg.verify1).cost) := linear (by intro i;unfold size;omega)
      have b : Poly size (fun i => (i.k.I.machine ID.Alg.verify2).cost) := linear (by intro i;unfold size;omega)
      exact ((const K).mul (((((((args.cost.add pr).add h).add p).add a).add b).add (const 1)).pow d)).of_le
        fun i => F ⟨i.k.p,i.k.I,i.k.r,i.k.h,_⟩)
noncomputable def bypass (ch : Fin 4) : Wire input :=
  let phase := if ch=1 then literal input [true] else st.atField 0
  recv.pair (key.pair (tupleW [phase,st.atField 1,(st.atField 2).part false,st.atField 3]))
noncomputable def install (ch : Fin 4) : Wire input := IDMarkedDispatch.choose (send ch) (literal input []) (localOut ch) (bypass ch)
theorem execution (i : Job) (ch : Fin 4) (v : Data i) :
    ((install ch).gate i).M.run (input.word i v)=PMF.pure
      (let a := IDMarkedResume.after i.j v.g ch v.q v.s v.recv v.c;encodeTuple [a.1,store v.vk a.2]) := by
  apply ((install ch).run i v).trans
  apply congrArg PMF.pure
  obtain ⟨_,rx,_,ky,ss⟩ := fields i v
  have tail : ((st.atField 2).part false).value i v=encodeTuple v.s.1.2.tail := by
    change Turing.MultiTapeTM.dropFrame ((st.atField 2).value i v)=_
    simp [value_at,ss,IDResumeRegisters.word,nth_tuple,List.getD,IDResumeRegisters.tailStream]
  have pair (u v' : Wire input) : (u.pair v').value i v=encodeTuple [u.value i v,v'.value i v] := rfl
  have fwd : (bypass ch).value i v=encodeTuple [v.recv,store v.vk (IDMarkedResume.forwarded ch v.s)] := by
    simp only [bypass,pair]
    by_cases h : ch=1 <;> simp [bypass,tuple_value,rx,ky,tail,value_at,ss,IDResumeRegisters.word,IDMarkedResume.forwarded,
      store,nth_tuple,List.getD,h,literal]
  have dec : (send ch).value i v=IDRequestRoute.optionWord (IDMarkedResume.request i.j ch v.q v.s) := rfl
  change (if (send ch).value i v=[] then (localOut ch).value i v else (bypass ch).value i v)=_
  rw [dec]
  rw [fwd]
  cases eq : IDMarkedResume.request i.j ch v.q v.s with
  | none => simp [IDMarkedResume.after,eq,IDRequestRoute.optionWord,localOut,Wire.feed]
  | some w =>
    have nz : encodeTuple [w]≠[] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
    simp [IDMarkedResume.after,eq,IDRequestRoute.optionWord,nz]
end Foundations.IDMarkedPost
