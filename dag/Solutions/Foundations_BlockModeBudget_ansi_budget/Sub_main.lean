import Definitions.Def_Foundations_BlockModeBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling
open HashAuthMachine (decoded decodeP)
open Foundations.BlockModeBudget

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (G E : Machine) (L w : ℕ) :
    let C := CBCTagMachine.machine p c (L+1) G
    (ANSIRawMachine.machine p c k j G E L w).cost ≤ ansi p c k j L w C.time G.cost E.cost := by
  exact Foundations.BlockModeBudget.ansi_cost p c k j G E L w
