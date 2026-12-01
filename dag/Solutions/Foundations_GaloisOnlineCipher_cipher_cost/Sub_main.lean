import Definitions.Def_Foundations_GaloisOnlineCipher

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open Foundations.GaloisOnlineCipher

theorem solution (B L t : ℕ) (A : Machine 1) (x : W) : (machine B L t A x).cost≤charge B L t A x*A.cost := by
  exact GaloisOnlineCipher.cost B L t A x
