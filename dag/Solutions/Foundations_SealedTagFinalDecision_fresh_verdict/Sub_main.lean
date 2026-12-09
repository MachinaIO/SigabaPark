import Definitions.Def_Foundations_SealedTagFinalDecision

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
open SealedTagOneSignature (W)
open SealedTagFinalGrammar (valid)
open Foundations.SealedTagFinalDecision

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (D H v n t : ℕ) (q pad : W) (xs : List W)
    (hp : (MAC.paramsWord p).length≤D) (hk : k.length≤D) (hn : n≤D) (hq : q.length≤D) (hw : pad.length≤n)
    (hl : (encodeTuple xs).length≤D) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤D) :
    (machine p I k D H v n t).run (encodeTuple [pad,q,encodeTuple xs])=
      (verdict p I k v n t q pad xs).map (fun b => encodeTuple [[b],SealedTagAppendTape.state []]) := by
  exact SealedTagFinalDecision.decision p I k D H v n t q pad xs hp hk hn hq hw hl count each
