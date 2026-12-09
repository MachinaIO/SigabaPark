import Definitions.Def_Foundations_SigmaOrRawGuardedLaw

namespace Foundations.SigmaOrRawGuardedLaw
open SigabaNeo Cslib IDHostCircuit SigmaActiveFiveGame SigmaOrRawGuardedInstall
open SigmaOrRawPlanted (Args port)
open SigmaOrRawPrepared (ix slot rq ok)

theorem _root_.solution (a : Args) (s : Bank) (j : ℕ) (c st header witness statement : Word)
    (header_eq : a.request=encodeTuple [header,witness,statement])
    (fit : (encodeTuple [false::pack s,encodeTuple [unary j,c]]).length ≤ (port a).N)
    (room : s.length < (port a).T) (live : s[j]?=some (some st)) :
    let input := encodeTuple [false::pack s,encodeTuple [unary j,c]]
    let next := false::pack (s.set j none)
    ((SigmaOrRawInstall.parts (config a)).answer).run input=
      if c.length=a.abi.h then
        ((raw a).run (encodeTuple [header,witness,statement,st,c])).map fun res => encodeTuple [nth 0 res,next]
      else PMF.pure (encodeTuple [[],next]) := by
  apply answer <;> assumption

end Foundations.SigmaOrRawGuardedLaw
