import Definitions.Def_Foundations_OAEPSelectedImageTape
namespace Foundations.OAEPSelectedImageTape
open SigabaNeo SigabaNeo.Tape Cslib Turing ROM OAEPGuardedGame OAEPImageSampler
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot GlueP MerkleBounds
theorem _root_.solution (D : Trapdoor) (N : ℕ) (pk sk : ROM.Word) (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (j : Option ℕ) (target : ROM.Word) (seen : List ROM.Word)
    (cap : (encodeTuple [packet pk,counter j,target,encodeTuple seen]).length≤N) :
    (machine D N).run (encodeTuple [packet pk,counter j,target,encodeTuple seen])=
      (if j=some 0 then PMF.pure target else (TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).map
        (fun y => encodeTuple [y,counter (next j),target,encodeTuple (y::seen)]) := by
  exact OAEPSelectedImageTape.law D N pk sk hk j target seen cap
end Foundations.OAEPSelectedImageTape
