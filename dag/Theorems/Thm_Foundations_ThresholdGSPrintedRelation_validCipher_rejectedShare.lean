import Definitions.Def_Foundations_ThresholdGSPrintedRelation

open Foundations Foundations.ThresholdGSPrintedRelation
open SigabaNeo ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem Foundations.ThresholdGSPrintedRelation.validCipher_rejectedShare {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g tag : G) (nontrivial : g≠1) (gen : Word → Word → StateT σ PMF Word) :
    let R := cipherRelation desc exp code g
    proofPort R gen (encodeTuple [exp 1,encodeTriple code (tag,g,tag)]) =
      gen (exp 1) (encodeTriple code (tag,g,tag)) ∧
    proofPort R gen (encodeTuple [exp 0,encodeTriple code (1,g,1)])=pure [] := by
  sorry
