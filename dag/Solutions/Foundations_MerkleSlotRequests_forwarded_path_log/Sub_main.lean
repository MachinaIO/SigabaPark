import Definitions.Def_Foundations_MerkleSlotRequests

open Foundations Foundations.MerkleSlotRequests Cslib IndexedSignatureTree MerkleTreeOracle MerkleSlotSimulation
variable {I W K S C : Type} [DecidableEq I]

theorem solution (pool : ℕ → K × S) (pk : K) (sk : S) (g : ℕ) (seen : Visits I)
    (serial : K → W) (sign : S → I → W → C) (m : W) : ∀ (v p : List I) (l : List (I × W)),
    ProbOracleComp.runWith (fun q t => PMF.pure (logged sign sk q t))
      (path pool pk g seen serial sign m v p) l = PMF.pure
      (signPath (paired pool pk sk g seen) serial sign m v p,
        l ++ selected g seen (entries (publicKey pool pk g seen) serial m v p)) := by
  exact Foundations.MerkleSlotRequests.trace pool pk sk g seen serial sign m
