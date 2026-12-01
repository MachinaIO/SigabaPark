import Definitions.Def_Foundations_ThresholdGSShareWireTape

open Foundations Foundations.ThresholdGSShareWireTape
open SigabaNeo Cslib ROM RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSProgrammedShares ThresholdGSPrintedRelation ROMProofQueryGame ThresholdElGamalFull
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (k : ZMod q) (gen : Word → Word → StateT σ PMF Word) (s : σ) (n B : ℕ)
    (lens : ∀ x, (code x).length=n) (cap : ∀ x t, ∀ r ∈ (proofPort (cipherRelation desc exp code g) gen x t).support,
      r.1.length≤B) :
    let O := fun z : Fin 1 × Word => proofPort (cipherRelation desc exp code g) gen z.2
    (machine (exp k).length n B).runWith O (encodeTuple [exp k,code (power g k),code v,code (power v k)]) s =
      gen (exp k) (statementWord code v (power g k) (power v k)) s := by
  exact Foundations.ThresholdGSShareWireTape.submit desc exp code g v k gen s n B lens cap
