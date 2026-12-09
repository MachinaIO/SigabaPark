import Definitions.Def_Foundations_MerkleRandomPathDriver

open Foundations Foundations.MerkleRandomPathDriver SigabaNeo Foundations.SignatureExchangeDriver

theorem solution (w d l : ℕ) (h : W → W) (M : Machine) (A : Machine 1) (x : W) :
    (attacker w d l M A).runWith (PRF.evalOracle (d*w+1) (fun q => PMF.pure (h q))) x ()=
      A.runWith (signing w d l h M) x () := by
  exact Foundations.MerkleRandomPathDriver.execution w d l h M A x
