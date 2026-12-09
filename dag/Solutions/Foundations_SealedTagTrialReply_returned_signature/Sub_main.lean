import Definitions.Def_Foundations_SealedTagTrialReply

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagTrialReply

theorem solution (B v n t : ℕ) (keep yes : Bool) (msg reply : W) (rs : History) (hv : v≤B) (hn : n≤B)
    (hm : msg.length≤B) (hr : reply.length≤B) (ht : t≤B) (hs : (state rs).length≤B)
    (room : 4*v+4*(msg.length+max reply.length t)+2*n+5≤B) :
    let tag := if keep then reply else zeroTag t
    (machine B v n t).run (encodeTuple [reply,msg,[keep],EtMM.flagW yes,state rs])=
      (outcome v n keep yes msg tag rs).map fun z => encodeTuple [z.1,state z.2] := by
  exact SealedTagTrialReply.law B v n t keep yes msg reply rs hv hn hm hr ht hs room
