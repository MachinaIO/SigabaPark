import Definitions.Def_Foundations_MerkleSlotKeys

open Foundations Foundations.MerkleSlotKeys Cslib Cslib.Probability.PMF MerkleSlotSimulation IndexedSignatureTree MerkleTreeOracle
variable {I K S W C Coins α : Type} [DecidableEq I] {N : ℕ}

theorem solution (gen : Coins → K × S) [Fintype Coins] [Nonempty Coins] (fallback : K × S)
    (g : Fin N) (serial : K → W) (sign : S → I → W → C)
    (A : K → ProbOracleComp (SignReply I W K C) α) :
    ((uniformOfFintype Coins).bind fun coin => (uniformOfFintype (Fin N → Coins)).bind fun t =>
      let pk := (gen coin).1
      let keys := pool gen fallback t
      (ProbOracleComp.runWith (host sign (gen coin).2)
        (driver keys pk g.val serial sign (A (publicKey (I := I) keys pk g.val [] [])) []) ()).map Prod.fst) =
    (uniformOfFintype (Fin N → Coins)).bind fun t =>
      let keys := pool gen fallback t
      ProbOracleComp.runWith (honest keys serial sign) (A (keys 0).1) [] := by
  exact Foundations.MerkleSlotKeys.random gen fallback g serial sign A
