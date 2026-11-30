import Definitions.Def_Foundations_MerklePrefixGame

open Foundations Foundations.MerklePrefixGame Cslib Cslib.Probability.PMF MerkleSlotExperiment MerkleSlotExtraction
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype I] [Fintype Coins] [Nonempty Coins]

theorem solution (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((eager gen serial sign d A).map (test (accepts serial verify d Q))) true ≤
      (Q*d : ℕ) * (MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true := by
  exact Foundations.MerklePrefixGame.security gen fallback d Q hd serial hinj sign verify A
