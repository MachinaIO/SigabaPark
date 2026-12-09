import Definitions.Def_Foundations_OAEPImageJournal

namespace Foundations.OAEPImageJournal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GGMHM GlueP
open OAEPGuardedGame OAEPImageSampler
open MerkleBounds


theorem _root_.solution (D : Trapdoor) (n : ℕ) (pk sk : Word) (key : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (seen : List Word) (cap : (encodeTuple [packet pk,encodeTuple seen]).length≤n) :
    (service D n).run (encodeTuple [packet pk,encodeTuple seen]) =
      ((TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).map
        (fun y => encodeTuple [y,encodeTuple (y::seen)]) := by
  exact law D n pk sk key seen cap

end Foundations.OAEPImageJournal
