import Definitions.Def_Foundations_SealedTagPadRequest

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state)
open Foundations.SealedTagPadRequest

theorem solution (p : MAC.Params) (B H v : ℕ) (m : W) (rs : History) (hm : m.length≤B)
    (hs : (state rs).length≤B) (hd : SealedTagSigningGate.dummyLen p≤B) (hv : v≤B) :
    let msg := SealedTagTrialCap.message p H m rs
    (machine p B H v).run (encodeTuple [state rs,m])=
      (uniformWord v).map (fun iv => encodeTuple [iv,encodeTuple [iv,SealedTagTrialRequest.saved p 0 msg rs]]) := by
  exact SealedTagPadRequest.request p B H v m rs hm hs hd hv
