import Definitions.Def_Foundations_BlockMACPackage

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape
open HashAuthMachine (limit sentinel signer verifier decoded run_verifier stageCost totalCost decodeP)
open Foundations.BlockMACPackage

theorem Foundations.BlockMACPackage.machine_budget (p : MAC.Params) (b : Word) (M : Machine) (hd : M.Deterministic) :
    MAC.cost (impl p b M hd) ≤ totalCost
      (limit (MAC.paramsWord p) b
        p.keyLen (p.msgLens.sup id) M.time) M.cost := by
  sorry
