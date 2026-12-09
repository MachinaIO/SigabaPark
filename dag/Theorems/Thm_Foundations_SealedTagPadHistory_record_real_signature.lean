import Definitions.Def_Foundations_SealedTagPadHistory

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open SealedTagOneSignature (History W wire record)
open SealedTagAppendTape (tally state publicLog)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagPadHistory

theorem Foundations.SealedTagPadHistory.record_real_signature (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad m iv : W) (rs : History)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B)
    (fits : ∀ tag∈(MAC.sign p I k m).support,m.length+tag.length≤B ∧ (wire (record false m tag iv pad)).length≤B) :
    (machine B p I k).run (encodeTuple [pad,m,iv,state rs])=
      (MAC.sign p I k m).map (fun tag => let r := record false m tag iv pad;encodeTuple [wire r,state (r::rs)]) := by
  sorry
