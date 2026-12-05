import Definitions.Def_Foundations_ThresholdGSPrintedRelation

open Foundations Foundations.ThresholdGSPrintedRelation
open SigabaNeo ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (k : ZMod q) (gen : Word → Word → StateT σ PMF Word) :
    proofPort (cipherRelation desc exp code g) gen
      (encodeTuple [exp k,encodeTriple code (v,power g k,power v k)]) =
      gen (exp k) (encodeTriple code (v,power g k,power v k)) := by
  exact Foundations.ThresholdGSPrintedRelation.swapped_valid desc exp code g v k gen
