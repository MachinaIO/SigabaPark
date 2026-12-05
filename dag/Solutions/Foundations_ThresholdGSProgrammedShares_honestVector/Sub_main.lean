import Definitions.Def_Foundations_ThresholdGSProgrammedShares

open Foundations Foundations.ThresholdGSProgrammedShares
open SigabaNeo Cslib ROM ThresholdElGamalFull ThresholdGSROMProofShares ROMProofQueryGame
open ThresholdGSROMCCA Cslib.Crypto.Protocols.SecretSharing ThresholdGSPrintedRelation
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution {σ : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (sk : Fin N → ZMod q) (proof : Word → Word → StateT σ PMF Word) (hash : Word → StateT σ PMF Word) :
    ProbOracleComp.runWith (hashProofPort (cipherRelation desc exp code g) proof hash)
      (serialize exp code (calls g v sk)) =
      (List.finRange N).mapM (m:=StateT σ PMF) (fun i => do
        let w := power v (sk i)
        let π ← proof (exp (sk i)) (statementWord code v (power g (sk i)) w)
        pure (w,π)) := by
  exact Foundations.ThresholdGSProgrammedShares.vector desc exp code g v sk proof hash
