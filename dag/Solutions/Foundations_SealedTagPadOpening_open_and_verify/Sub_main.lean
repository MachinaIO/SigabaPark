import Definitions.Def_Foundations_SealedTagPadOpening

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open SealedTagOneSignature (W)
open RevocationTree.Call (single singleCost single_cost)
open Foundations.SealedTagPadOpening

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k u pad : W) (B n t : ℕ) (hp : (MAC.paramsWord p).length≤B)
    (hk : k.length≤B) (hu : u.length≤n) (hn : n≤B) (hw : pad.length≤n) :
    (machine p I k B n t).run (encodeTuple [u,pad])=(SealedTagOpeningGame.openWith p I k t u pad).map (fun b => [b]) := by
  exact SealedTagPadOpening.opening p I k u pad B n t hp hk hu hn hw
