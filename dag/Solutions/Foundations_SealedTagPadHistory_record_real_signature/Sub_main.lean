import Definitions.Def_Foundations_SealedTagPadHistory

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open SealedTagOneSignature (History W wire record)
open SealedTagAppendTape (tally state publicLog)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagPadHistory

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad m iv : W) (rs : History)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B)
    (fits : ∀ tag∈(MAC.sign p I k m).support,m.length+tag.length≤B ∧ (wire (record false m tag iv pad)).length≤B) :
    (machine B p I k).run (encodeTuple [pad,m,iv,state rs])=
      (MAC.sign p I k m).map (fun tag => let r := record false m tag iv pad;encodeTuple [wire r,state (r::rs)]) := by
  exact SealedTagPadHistory.commit B p I k pad m iv rs hpw hk hp hi hm hs fits
