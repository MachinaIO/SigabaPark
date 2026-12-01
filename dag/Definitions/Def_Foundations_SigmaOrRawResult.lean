import Definitions.Def_Foundations_SigmaOrRawDispatch

namespace Foundations.SigmaOrRawResult
open SigabaNeo Cslib ShamirRoot IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawIndex (Args)
open SigmaOrRawPrepared (Word slot next rq ok ctx)
theorem fields (N : ℕ) (res count old req slot bank : Word)
    (fit : (encodeTuple [res,encodeTuple [count,old,req,slot,bank]]).length≤N) :
    (SigmaOrRawAnswer.fields.gate N).M.run (encodeTuple [res,encodeTuple [count,old,req,slot,bank]])=
      PMF.pure (encodeTuple [count,old,req,slot,nth 0 res,bank]) := by
  let x : SigmaOrRawFields.domain.D N := ⟨_,fit⟩
  apply (SigmaOrRawAnswer.fields.run N x).trans
  apply congrArg PMF.pure
  have v (u : Wire SigmaOrRawFields.domain) (k : ℕ) := value_at u k N x
  unfold SigmaOrRawAnswer.fields
  simp only [tuple_value,List.map_cons,List.map_nil,v]
  simp [x,SigmaOrRawFields.domain,root,nth_tuple,List.getD]
theorem run (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=
      (M.run (rq i s q)).map (fun res => SigmaOrRawAnswerGate.out i.T b s (ok q) (slot i s q) (nth 0 res) (next i s q)) := by
  let raw := encodeTuple [b::pack s,q]
  let c := ctx b s q (slot i s q) (next i s q)
  let a := SigmaOrRawAnswer.before i
  let p := SigmaOrRawAnswer.call i M
  let f := SigmaOrRawAnswer.fields.gate p.bound
  let m := fun res : Word => encodeTuple [res,c]
  let mid := fun res : Word => encodeTuple [unary s.length,b::pack s,ok q,slot i s q,nth 0 res,next i s q]
  let D := M.run (rq i s q)
  have h : p.M.run raw=D.map m := SigmaOrRawCall.pre a M raw (rq i s q) c D id
    (SigmaOrRawPrepared.run i b s q fit cap) (PMF.map_id D).symm
  exact SigmaOrRawCall.post p f (SigmaOrRawAnswerGate.stage f.bound i.T) raw D m mid _ h
    (fun res len => fields _ _ _ _ _ _ _ len)
    (fun res len => SigmaOrRawAnswerGate.law _ _ _ _ _ _ _ _ len)
end Foundations.SigmaOrRawResult
