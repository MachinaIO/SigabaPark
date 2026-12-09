import Definitions.Def_Foundations_OneAssociatedPrivacyReply

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open OneAssociatedGame (W)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open Foundations.OneAssociatedPrivacyReply

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k c flag d st : W) (hk : k.length≤B)
    (hp : (MAC.paramsWord p).length≤B) (ht : (I.machine MAC.Alg.sign).time≤B)
    (hc : c.length≤B) (hf : flag.length≤B) (hd : d.length≤B) (hs : st.length≤B) :
    (machine B p I k).run (encodeTuple [c,flag,d,st])=(outcome p I k flag c d st).map (fun r => encodeTuple [r.1,r.2]) := by
  exact OneAssociatedPrivacyReply.law B p I k c flag d st hk hp ht hc hf hd hs
