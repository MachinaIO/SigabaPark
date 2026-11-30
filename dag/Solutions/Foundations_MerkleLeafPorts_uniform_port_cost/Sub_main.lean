import Definitions.Def_Foundations_MerkleLeafPorts

open Foundations Foundations.MerkleLeafPorts SigabaNeo
open Foundations.SignatureExchangeDriver (machine)

theorem solution (A : Machine 1) (n R : ℕ) :
    (machine (ports A.time n R) A).cost≤budget A.time n R*A.cost := by
  exact Foundations.MerkleLeafPorts.cost A n R
