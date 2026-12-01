import Definitions.Def_Foundations_GaloisOnlinePorts

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
open GaloisOnlineCipher (blocks reply)
open Foundations.GaloisOnlinePorts

theorem Foundations.GaloisOnlinePorts.shared_cost (B L t : ℕ) (A : Machine 2) (x : W) : (machine B L t A x).cost≤charge B L t A x*A.cost := by
  sorry
