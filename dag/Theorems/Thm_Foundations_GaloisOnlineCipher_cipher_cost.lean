import Definitions.Def_Foundations_GaloisOnlineCipher

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open Foundations.GaloisOnlineCipher

theorem Foundations.GaloisOnlineCipher.cipher_cost (B L t : ℕ) (A : Machine 1) (x : W) : (machine B L t A x).cost≤charge B L t A x*A.cost := by
  sorry
