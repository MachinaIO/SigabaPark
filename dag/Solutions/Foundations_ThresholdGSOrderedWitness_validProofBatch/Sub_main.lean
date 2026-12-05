import Definitions.Def_Foundations_ThresholdGSOrderedWitness

open Foundations Foundations.ThresholdGSOrderedWitness
open SigabaNeo Cslib Turing ROM ThresholdGSWitnessSession ThresholdElGamalFull
open ThresholdGSProgrammedShares ThresholdGSPrintedRelation ROMProofQueryGame
variable {G S : Type} [CommGroup G] {q : ℕ} [Fact q.Prime]

theorem solution (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g v : G)
    (proof : Word → Word → StateT S PMF Word) (ks : List (ZMod q)) (s : S) (n w L : ℕ)
    (width : ∀ a,(exp a).length=n) (grp : ∀ u,(code u).length=w)
    (reply : ∀ x y st r, r∈(proof x y st).support → r.1.length≤L) :
    let Q := 2*n+12*w+8
    let B := ThresholdGSWitnessCapacity.capacity Q w L ks.length
    let js := ks.map (job exp code g v)
    (ThresholdGSWitnessBatch.machine Q w B ks.length (store js []).length L).runWith
      (oracle desc exp code g proof) (store js []) s = reports exp code g v proof ks [] s := by
  exact Foundations.ThresholdGSOrderedWitness.physical desc exp code g v proof ks s n w L width grp reply
