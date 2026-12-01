import Definitions.Def_Foundations_SigmaReplayWitness

open Foundations Foundations.SigmaReplayWitness
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaReplayRecord


theorem solution (R : Relation) (p : Params) (A : Interface) (b : Branch R p A) (ss : SpecialSound R p A.impl)
    (y : R.Y) (t c z e v : List Bool) (ht : t.length=A.commit) (hc : IsChal p c) (he : IsChal p e)
    (hz : z.length=A.response) (hv : v.length=A.response) (ne : c≠e)
    (first : Accepting p A.impl y t c z) (second : Accepting p A.impl y t e v) :
    let k := transcriptPrefix A (R:=R) y t
    let M := SigmaReplayExtractTape.machine k.length p.chalLen A.response (2*A.witness+1) (A.impl.machine Alg.extract)
    ∀ out∈(M.run (encodeTuple (fields true k c z++fields true k e v))).support,
      ∃ witness,R.IsWitWord witness y ∧ out=true::encodeTuple [witness] := by
  exact Foundations.SigmaReplayWitness.accepted R p A b ss y t c z e v ht hc he hz hv ne first second
