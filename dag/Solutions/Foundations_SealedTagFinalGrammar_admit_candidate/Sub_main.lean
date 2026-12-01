import Definitions.Def_Foundations_SealedTagFinalGrammar

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR MultiTapeTM HashSignS
open SealedTagOneSignature (W)
open Foundations.SealedTagFinalGrammar

theorem solution (D v n t : ℕ) (pad q log : W) (hp : pad.length≤D) (hq : q.length≤D) (hl : log.length≤D) :
    (machine D v n t).run (encodeTuple [pad,q,log])=PMF.pure (encodeTuple [encodeTuple [q,log],
      encodeTuple [GaloisRoundPacket.ad q,pad],EtMM.flagW (valid v n t q)]) := by
  exact SealedTagFinalGrammar.prepared D v n t pad q log hp hq hl
