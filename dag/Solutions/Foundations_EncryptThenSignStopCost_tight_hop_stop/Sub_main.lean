import Definitions.Def_Foundations_EncryptThenSignStopCost

open Foundations Foundations.EncryptThenSignStopCost SigabaNeo Cslib EncryptThenSignIntegrity EncryptThenSignStopTape

theorem solution (B T : ℕ) (b : Signature.Params) (s : Impl Signature.sig) (K : Keys) (ct : CT) (l : List CT)
    (hb : 1≤B) (hp : (Signature.paramsWord b).length≤B) (hpk : K.pkS.length≤B) (hr : K.r.length≤B)
    (ht : (s.machine Signature.Alg.verify).time≤B) (hc : (wire ct).length≤B)
    (hl : l.length≤T) (hw : ∀ z∈l,(wire z).length≤B)
    (hfull : (encodeTuple (l.map wire)).length≤B) (hcomp : (encodeTuple (l.map Prod.fst)).length≤B)
    (native : (Signature.verify b s K.pkS (encodeTuple [ct.1,K.r]) ct.2).map (fun w => decide (w=[true])) =
      PMF.pure (K.verify K.pkS (ct.1,K.r) ct.2)) :
    (machine B T b s K.pkS K.r).run (encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]) =
      PMF.pure [EncryptThenSignPublicStop.trip K (.inr (.inl ct)) l] := by
  exact Foundations.EncryptThenSignStopCost.publicTest B T b s K ct l hb hp hpk hr ht hc hl hw hfull hcomp native
