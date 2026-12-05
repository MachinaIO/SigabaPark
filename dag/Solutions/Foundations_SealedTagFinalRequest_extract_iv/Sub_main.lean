import Definitions.Def_Foundations_SealedTagFinalRequest

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM HashSignS MultiTapeTM
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagFinalRequest

theorem solution (D : ℕ) (q : W) (rs : History) (hq : q.length≤D) (hs : (state rs).length≤D) :
    (machine D).run (encodeTuple [state rs,q])=PMF.pure (encodeTuple [GaloisRoundPacket.field q,encodeTuple [q,publicLog rs]]) := by
  exact SealedTagFinalRequest.request D q rs hq hs
