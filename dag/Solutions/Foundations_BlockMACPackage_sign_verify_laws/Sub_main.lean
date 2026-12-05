import Definitions.Def_Foundations_BlockMACPackage

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM HashAuthTape
open HashAuthMachine (limit sentinel signer verifier decoded run_verifier stageCost totalCost decodeP)
open Foundations.BlockMACPackage

theorem solution (p : MAC.Params) (b : Word) (M : Machine) (hd : M.Deterministic)
    (k m : Word) (hk : k.length = p.keyLen) (hm : MAC.IsMsg p m) :
    MAC.sign p (impl p b M hd) k m = ((M.run (encodeTuple [b,k,m])).map StreamCipher.dec1) ∧
    ∀ t, MAC.accepts p (impl p b M hd) k m t =
      (((M.run (encodeTuple [b,k,m])).map StreamCipher.dec1)).map fun u => decide (u=t) := by
  exact Foundations.BlockMACPackage.laws p b M hd k m hk hm
