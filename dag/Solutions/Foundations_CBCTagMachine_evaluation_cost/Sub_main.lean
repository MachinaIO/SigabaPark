import Definitions.Def_Foundations_CBCTagMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI CBCChain CBCTagTape MerkleBounds
open Foundations.CBCTagMachine

theorem solution (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine) :
    (machine p q L G).cost ≤ factor p q L * G.cost^6 := by
  exact Foundations.CBCTagMachine.cost p q L G
