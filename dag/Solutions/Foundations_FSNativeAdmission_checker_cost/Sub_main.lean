import Definitions.Def_Foundations_FSNativeAdmission

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedDispatcher
open IDHostCircuit FDHRuntimeWires ShamirRoot Cascade.PacketChain
open Foundations.FSNativeAdmission

theorem solution  : ∃ K d : ℕ,∀ (C : Machine) (T : ℕ), (checker C T).M.cost≤K*(T+C.cost+1)^d := by
  classical
  exact FSNativeAdmission.price 
