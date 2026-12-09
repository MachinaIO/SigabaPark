import Definitions.Def_Foundations_IDPrivateRouter
/-! # Native postprocessor for the private verifier bank
The saved request is combined with a sampled local transition. Forwarded and
malformed requests discard that sample. Beginning impersonation changes the
phase without changing the bank. -/
namespace Foundations.IDPrivatePort
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateRouter MerkleBounds
noncomputable def keyParams : B := IDCheckedRegisters.param input Job.pw
  (linear (by intro i;unfold size;omega))
noncomputable def packet : B :=
  let s := ((root input).atField 0).atField 1
  let q := ((root input).atField 0).atField 0
  tupleW [keyParams,s.atField 0,q.atField 0,s.atField 2,q.atField 1]
def packed (vk q w : W) (phase : Bool) (l : List W) := encodeTuple [encodeTuple [q,state vk phase l],w]
theorem prepared (i : Job) (vk q w : W) (phase : Bool) (l : List W) (fit : (packed vk q w phase l).length ≤ i.N) :
    packet.value i ⟨_,fit⟩=encodeTuple [i.pw,vk,nth 0 q,encodeTuple l,nth 1 q] := by
  let d : input.D i := ⟨_,fit⟩
  have base : (root input).value i d=packed vk q w phase l := rfl
  have param : keyParams.value i d=i.pw := rfl
  change packet.value i d=_
  simp only [packet,tuple_value,List.map_cons,List.map_nil,value_at,base,param,packed,state,nth_tuple,
    List.getD_cons_zero,List.getD_cons_succ]
noncomputable def invoke (op : Bool) (i : Job) (M : Machine) :=
  seq (packet.gate i) (IDPrivateCall.build op ((packet.gate i).bound,i.r) M)
noncomputable def capture (op : Bool) (i : Job) (M : Machine) :=
  IDHostPacket.pair i.N ((root input).gate i) (invoke op i M)
noncomputable def choose (ch : Fin 4) : B :=
  let a := (root input).atField 0
  let v := (root input).atField 1
  let q := (a.atField 0).atField 0
  let s := (a.atField 0).atField 1
  let w := a.atField 1
  let yes := literal input [true]
  let no := literal input []
  let test := IDMarkedDispatch.choose
  let idle := tupleW [no,s]
  let forward := tupleW [w,s]
  let next := tupleW [w,tupleW [s.atField 0,yes,s.atField 2]]
  let changed := tupleW [v.atField 0,tupleW [s.atField 0,yes,v.atField 1]]
  if ch=0 then test (s.atField 1) yes idle forward
  else if ch=1 then next
  else test (s.atField 1) yes
    (test q (tupleW [tag,q.atField 1]) forward
      (test (IDSlotDecode.decode Job.r rprice q) no idle changed)) idle
def rebudget (i : Job) (N : ℕ) := {i with N:=N}
noncomputable def post (ch : Fin 4) (i : Job) (M : Machine) :=
  let s := capture (decide (ch=2)) i M
  seq s ((choose ch).gate (rebudget i s.bound))
end Foundations.IDPrivatePort
