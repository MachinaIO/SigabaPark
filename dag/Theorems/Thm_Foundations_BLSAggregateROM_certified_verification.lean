import Definitions.Def_Foundations_BLSAggregateCorrect

open SigabaNeo Foundations Foundations.ROM

theorem Foundations.BLSAggregateROM.certified_verification {I : Type} (P : Pairing.Certified.Params) (pop : Bool)
    (H : BLSAggregateROM.Hash (I := I) P) (entries : List (BLSAggregateROM.Key P × I))
    (sig : Word) :
    BLSAggregateROM.aggregateAccepts P pop H entries sig ↔
      sig = P.val.g1 ((entries.map (BLSAggregateROM.contribution P pop H)).sum % P.val.q) := by
  sorry
