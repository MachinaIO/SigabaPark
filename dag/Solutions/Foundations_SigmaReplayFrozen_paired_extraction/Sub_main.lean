import Definitions.Def_Foundations_SigmaReplayFrozen

open Foundations Foundations.SigmaReplayFrozen
open SigabaNeo Cslib SigmaReplayRecord SigmaReplayExtractTape GQTape ShamirRoot RSAHashWires RSAHashStages


theorem solution (g n u h r w : ℕ) (Q E : Machine) (coins before after old fresh k l c e z v : W) (b d : Bool)
    (gc : coins.length=g) (nb : before.length=n) (na : after.length=n) (ho : old.length=h) (hf : fresh.length=h)
    (hk : k.length=u) (hl : l.length=u) (hc : c.length=h) (he : e.length=h) (hz : z.length=r) (hv : v.length=r)
    (first : Q.run (encodeTuple [coins,before])=PMF.pure (encodeTuple (fields b k c z)))
    (second : Q.run (encodeTuple [coins,after])=PMF.pure (encodeTuple (fields d l e v)))
    (out : ∀ y∈(E.run (req k c z e v)).support,y.length=w) :
    (stage g n u h r w Q E).M.run (encodeTuple [coins,before,after,old,fresh])=
      if ok b d k l c e then (E.run (req k c z e v)).map (true::·) else PMF.pure (false::List.replicate w false) := by
  exact Foundations.SigmaReplayFrozen.run g n u h r w Q E coins before after old fresh k l c e z v b d gc nb na ho hf hk hl hc he hz hv first second out
