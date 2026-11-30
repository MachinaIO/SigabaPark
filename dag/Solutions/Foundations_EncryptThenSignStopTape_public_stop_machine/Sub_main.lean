import Definitions.Def_Foundations_EncryptThenSignStopTape

open Foundations Foundations.EncryptThenSignStopTape SigabaNeo Cslib
open Foundations.EncryptThenSignIntegrity (W CT Keys)

theorem solution (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (pk rid : W) (ct : CT) (l : List CT)
    (hb : 1≤B) (hpk : pk.length≤B) (hr : rid.length≤B) (hp : (Signature.paramsWord b).length≤B)
    (ht : (s.machine Signature.Alg.verify).time≤B)
    (hc : (wire ct).length≤B) (hl : l.length≤T) (hw : ∀ z∈l,(wire z).length≤B)
    (hfull : (encodeTuple (l.map wire)).length≤B) (hcomp : (encodeTuple (l.map Prod.fst)).length≤B) :
    (machine B T b s pk rid).run (encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]) =
      (Signature.verify b s pk (encodeTuple [ct.1,rid]) ct.2).map (fun v =>
        [decide (ct∉l ∧ ct.1∈l.map Prod.fst) && decide (v=[true])]) := by
  exact Foundations.EncryptThenSignStopTape.law B T b s pk rid ct l hb hpk hr hp ht hc hl hw hfull hcomp
