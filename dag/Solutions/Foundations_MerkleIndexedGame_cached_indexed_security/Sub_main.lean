import Definitions.Def_Foundations_MerkleIndexedGame

open Foundations Foundations.MerkleIndexedGame Cslib MerkleSlotExperiment MerkleSlotExtraction
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

theorem solution (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((honestViews gen fallback (Q*d) serial sign A).map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (signatureGame gen fallback (Q*d) serial sign verify A) true := by
  exact Foundations.MerkleIndexedGame.security gen fallback d Q hd serial hinj sign verify A
