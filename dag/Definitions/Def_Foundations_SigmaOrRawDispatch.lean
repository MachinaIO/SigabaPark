import Definitions.Def_Foundations_SigmaOrRawPrepared

namespace Foundations.SigmaOrRawDispatch
open SigabaNeo Cslib ShamirRoot SigmaActiveFiveGame
open SigmaOrRawIndex (Args)
open SigmaOrRawPrepared (Word slot next rq ok ctx)
theorem run (i : Args) (M : Machine) (b : Bool) (s : Bank) (q : Word)
    (fit : (encodeTuple [b::pack s,q]).length ≤ i.N) (cap : s.length ≤ i.T)
    (D : PMF Word) (respond : M.run (rq i s q)=D.map (fun z => encodeTuple [z])) :
    (SigmaOrRawAnswer.stage i M).M.run (encodeTuple [b::pack s,q])=
      D.map (fun z => SigmaOrRawAnswerGate.out i.T b s (ok q) (slot i s q) z (next i s q)) := by
  let raw := encodeTuple [b::pack s,q]
  let c := ctx b s q (slot i s q) (next i s q)
  let a := SigmaOrRawAnswer.before i
  let p := SigmaOrRawAnswer.call i M
  let f := SigmaOrRawAnswer.fields.gate p.bound
  let m := fun z : Word => encodeTuple [encodeTuple [z],c]
  let mid := fun z : Word => encodeTuple [unary s.length,b::pack s,ok q,slot i s q,z,next i s q]
  have init := SigmaOrRawPrepared.run i b s q fit cap
  have h : p.M.run raw=D.map m := SigmaOrRawCall.pre a M raw (rq i s q) c D (fun z => encodeTuple [z]) init respond
  exact SigmaOrRawCall.post p f (SigmaOrRawAnswerGate.stage f.bound i.T) raw D m mid _ h
    (fun z len => SigmaOrRawAnswer.outputFields _ _ _ _ _ _ _ len)
    (fun z len => SigmaOrRawAnswerGate.law _ _ _ _ _ _ _ _ len)
end Foundations.SigmaOrRawDispatch
