import Definitions.Def_Foundations_ThresholdGSPrintedRelation

open Foundations Foundations.ThresholdGSPrintedRelation
open SigabaNeo ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g v : G) (k : ZMod q) (different : v ≠ power g k)
    (gen : Word → Word → StateT σ PMF Word) :
    proofPort (cipherRelation desc exp code g) gen
      (encodeTuple [exp k,encodeTriple code (power g k,v,power v k)]) = pure [] := by
  exact Foundations.ThresholdGSPrintedRelation.printed_rejected desc exp code g v k different gen
