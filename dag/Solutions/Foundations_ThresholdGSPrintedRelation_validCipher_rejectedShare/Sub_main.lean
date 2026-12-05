import Definitions.Def_Foundations_ThresholdGSPrintedRelation

open Foundations Foundations.ThresholdGSPrintedRelation
open SigabaNeo ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g tag : G) (nontrivial : g≠1) (gen : Word → Word → StateT σ PMF Word) :
    let R := cipherRelation desc exp code g
    proofPort R gen (encodeTuple [exp 1,encodeTriple code (tag,g,tag)]) =
      gen (exp 1) (encodeTriple code (tag,g,tag)) ∧
    proofPort R gen (encodeTuple [exp 0,encodeTriple code (1,g,1)])=pure [] := by
  exact Foundations.ThresholdGSPrintedRelation.encryption_and_share desc exp code g tag nontrivial gen
