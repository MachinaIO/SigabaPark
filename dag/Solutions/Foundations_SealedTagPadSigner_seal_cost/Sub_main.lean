import Definitions.Def_Foundations_SealedTagPadSigner

open Foundations
open SigabaNeo Tape Tape.Prog Cslib Turing CSM TDFExchange
open OneAssociatedGame (W)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open RevocationTree.Call (single singleCost single_cost)
open SealedTagOneSignature (record wire)
open Foundations.SealedTagPadSigner

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :
    (machine B p I k).cost≤budget B I := by
  exact SealedTagPadSigner.cost B p I k
