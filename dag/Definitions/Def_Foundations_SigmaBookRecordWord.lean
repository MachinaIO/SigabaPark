import Definitions.Def_Foundations_SigmaBookRecordTapes

namespace Foundations.SigmaBookRecordWord
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaBookReplay SigmaBookBitmap SigmaBookRecordTapes
theorem onWord (A : Machine 1) (x bits w : List Bool) (g B h : ℕ) (hg : bits.length=g) (hw : w.length=B*h)
    (marks : B≤(evaluate A x bits (splitTape B h w)).1.length) :
    (bitmap A x g B h).run (encodeTuple [bits,w])=PMF.pure ((evaluate A x bits (splitTape B h w)).1.take B) := by
  let t := splitTape B h w
  let r := (evaluate A x bits t).1
  have enough : (r.take B).length=B := (List.length_take.trans (Nat.min_eq_left marks))
  have e := nomination (g:=g) (B:=B) (h:=h) A x bits (r.take B) (r.drop B) hg t
    (List.take_append_drop B r).symm enough
  have tape : encodeTuple [bits,full t]=encodeTuple [bits,w] := congrArg (fun u => encodeTuple [bits,u]) (blocks_eq B h w hw)
  exact (congrArg (bitmap A x g B h).run tape.symm).trans e
end Foundations.SigmaBookRecordWord
