import Definitions.Def_Foundations_MerkleIndexedForger

open Foundations Foundations.MerkleIndexedForger Cslib MerkleSlotSimulation MerkleTreeOracle
variable {I K S W C Coins : Type} [DecidableEq I]

theorem solution (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] [Fintype I] (fallback : K × S)
    (N : ℕ) [NeZero N] (pk : K) (sk : S) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) (Forgery I K W C)) (out : Option (I × W × C)) (log : List I)
    (h : (out,log) ∈ (ProbOracleComp.runWith (MerkleIndexCache.logged (sign sk))
        (forger gen fallback N pk serial sign A) []).support) :
    log.Nodup ∧ log.length≤Fintype.card I := by
  exact Foundations.MerkleIndexedForger.legal gen fallback N pk sk serial sign A out log h
