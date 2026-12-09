import Definitions.Def_Foundations_SigmaOrRawAnswerWires
import Definitions.Def_Foundations_SigmaOrRawCall

/-! The response port uses the original request, phase-tagged bank, and private
header. It computes the candidate response and retired bank internally and
selects the local reply after checking eligibility. -/
namespace Foundations.SigmaOrRawAnswer
open SigabaNeo Cslib ShamirRoot IDHostCircuit
open SigmaOrRawFields (domain)
open SigmaOrRawIndex (Args)
open SigmaOrRawAnswerTerms (saved update)
noncomputable def pre (i : Args) := IDHostPacket.pair i.N (saved.gate i)
  (IDHostPacket.pair i.N (SigmaOrRawIndex.index i) (update i))
noncomputable def args : Wire domain :=
  let u := root domain
  let rq := (u.atField 0).atField 0
  let ctx := (u.atField 0).atField 1
  let rest := u.atField 1
  rq.pair (tupleW [rest.atField 0,ctx.atField 0,ctx.atField 1,ctx.atField 2,rest.atField 1])
noncomputable def fields : Wire domain :=
  let u := root domain
  let z := (u.atField 0).atField 0
  let c := u.atField 1
  tupleW [c.atField 0,c.atField 1,c.atField 2,c.atField 3,z,c.atField 4]
noncomputable def before (i : Args) := seq (pre i) (args.gate (pre i).bound)
noncomputable def call (i : Args) (M : Machine) := SigmaOrRawCall.invoke (before i) M
noncomputable def stage (i : Args) (M : Machine) :=
  let c := call i M
  let f := fields.gate c.bound
  seq c (seq f (SigmaOrRawAnswerGate.stage f.bound i.T))
abbrev W := List Bool
theorem inputFields (N : ℕ) (rq old ok tag count bank : W)
    (fit : (encodeTuple [encodeTuple [rq,encodeTuple [old,ok,tag]],encodeTuple [count,bank]]).length≤N) :
    (args.gate N).M.run (encodeTuple [encodeTuple [rq,encodeTuple [old,ok,tag]],encodeTuple [count,bank]])=
      PMF.pure (encodeTuple [rq,encodeTuple [count,old,ok,tag,bank]]) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (args.run N x).trans
  apply congrArg PMF.pure
  have v (u : Wire domain) (k : ℕ) := value_at u k N x
  have pairVal (u t : Wire domain) : (u.pair t).value N x=encodeTuple [u.value N x,t.value N x] := rfl
  unfold args
  simp only [pairVal,tuple_value,List.map_cons,List.map_nil,v]
  simp [x,domain,root,nth_tuple,List.getD]
theorem outputFields (N : ℕ) (z count old ok tag bank : W)
    (fit : (encodeTuple [encodeTuple [z],encodeTuple [count,old,ok,tag,bank]]).length≤N) :
    (fields.gate N).M.run (encodeTuple [encodeTuple [z],encodeTuple [count,old,ok,tag,bank]])=
      PMF.pure (encodeTuple [count,old,ok,tag,z,bank]) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (fields.run N x).trans
  apply congrArg PMF.pure
  have v (u : Wire domain) (k : ℕ) := value_at u k N x
  unfold fields
  simp only [tuple_value,List.map_cons,List.map_nil,v]
  simp [x,domain,root,nth_tuple,List.getD]
end Foundations.SigmaOrRawAnswer
