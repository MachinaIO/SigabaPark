import Definitions.Def_Foundations_SealedTagPadResponse

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state)
open Foundations.SealedTagPadResponse

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad iv m : W) (rs : History)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B) (fits : ∀ tag∈(MAC.sign p I k m).support,
      m.length+tag.length≤B ∧ (wire (record false m tag iv pad)).length≤B) :
    (machine B p I k).run (encodeTuple [pad,iv,SealedTagTrialRequest.saved p 0 m rs])=
      (outcome p I k pad iv m rs).map (fun z => encodeTuple [z.1,state z.2]) := by
  exact SealedTagPadResponse.response B p I k pad iv m rs hpw hk hp hi hm hs fits
