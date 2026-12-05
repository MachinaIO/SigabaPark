import Definitions.Def_Foundations_ThresholdGSProgrammedReconstruction

open Foundations Foundations.ThresholdGSProgrammedReconstruction
open SigabaNeo Cslib ROM ThresholdElGamalFull ThresholdGSProgrammedShares
open ThresholdGSROMCCA ROMProofQueryGame Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (hL : L.card=p.threshold) (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word)
    (g : G) (order : ∀ v : G,v^q=1) (a : ZMod q) (r : Shamir.Randomness p)
    (readV : Word → Option G) (sim : Simulator) (pw : Word) (M : Machine 2) (input st : Word) :
    let issue := Simulator.step sim.proof pw
    let hash := Simulator.step sim.oracle pw
    M.runWith (port code readV hash (fun v => reconstruct p L code issue g (power g a) v
      (power v a) (fun j => Shamir.share p r a j))) input st =
    M.runWith (port code readV hash (fun v => ProbOracleComp.runWith
      (hashProofPort (ThresholdGSPrintedRelation.cipherRelation desc exp code g) (fun _ => issue) hash)
      (serialize exp code (calls g v (Shamir.share p r a))))) input st := by
  exact Foundations.ThresholdGSProgrammedReconstruction.adaptive p L hL desc exp code g order a r readV sim pw M input st
