import Definitions.Def_Foundations_SealedTagPadSigner

open Foundations
open SigabaNeo Tape Tape.Prog Cslib Turing CSM TDFExchange
open OneAssociatedGame (W)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open RevocationTree.Call (single singleCost single_cost)
open SealedTagOneSignature (record wire)
open Foundations.SealedTagPadSigner

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad m iv : W)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B) (hm : m.length≤B)
    (fits : ∀ t∈(MAC.sign p I k m).support,m.length+t.length≤B) :
    (machine B p I k).run (encodeTuple [pad,m,iv])=
      (MAC.sign p I k m).map (fun t => let w := wire (record false m t iv pad); encodeTuple [w,w]) := by
  exact SealedTagPadSigner.signed B p I k pad m iv hpw hk hp hi hm fits
