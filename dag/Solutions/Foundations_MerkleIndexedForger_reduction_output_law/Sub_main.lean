import Definitions.Def_Foundations_MerkleIndexedForger

open Foundations Foundations.MerkleIndexedForger Cslib MerkleSlotSimulation MerkleSlotKeys MerkleSlotExtraction MerkleTreeOracle
variable {I K S W C Coins : Type} [DecidableEq I]

theorem solution (gen : Coins → K × S) (fallback : K × S) {N : ℕ} (g : Fin N)
    (t : Fin N → Coins) (pk : K) (sk : S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) :
    let keys := pool gen fallback t
    let pub := fun j : ℕ => if j=g.val then pk else (keys j).1
    (ProbOracleComp.runWith (host sign sk) (localRun gen fallback g t pk serial sign A) ()).map Prod.fst =
      (ProbOracleComp.runWith (reference keys pk sk g.val serial sign) (record (A (pub 0)) []) []).map
        (fun z => extract serial (view pub z) g.val) := by
  exact Foundations.MerkleIndexedForger.localLaw gen fallback g t pk sk serial sign A
