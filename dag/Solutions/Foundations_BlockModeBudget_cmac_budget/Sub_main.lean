import Definitions.Def_Foundations_BlockModeBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling
open HashAuthMachine (decoded decodeP)
open Foundations.BlockModeBudget

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ) :
    (CMACStandardMachine.machine p c r k G T w).cost ≤ cmac p c r k T w G.time G.cost := by
  exact Foundations.BlockModeBudget.cmac_cost p c r k G T w
