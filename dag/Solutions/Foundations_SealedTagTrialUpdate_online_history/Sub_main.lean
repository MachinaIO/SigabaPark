import Definitions.Def_Foundations_SealedTagTrialUpdate

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open SealedTagOneSignature (Row History record wire W)
open SealedTagRecordTape (privateWord)
open SealedTagAppendTape (tally publicLog state)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagTrialUpdate

theorem solution (B v n : ℕ) (keep : Bool) (m tag : W) (rs : History) (hm : m.length+tag.length≤B)
    (hv : v≤B) (hn : n≤B) (ht : rs.length≤B) (hp : (packed rs).length≤B) (hw : (publicLog rs).length≤B)
    (room : 4*v+4*(m.length+tag.length)+2*n+5≤B) :
    (machine B v n).run (encodeTuple [encodeTuple [m,tag],[keep],tally rs,packed rs,publicLog rs])=
      (uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
        let r := record keep m tag iv pad
        encodeTuple [wire r,state (r::rs)] := by
  exact SealedTagTrialUpdate.update B v n keep m tag rs hm hv hn ht hp hw room
