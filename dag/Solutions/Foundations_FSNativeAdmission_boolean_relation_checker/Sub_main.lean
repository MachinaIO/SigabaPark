import Definitions.Def_Foundations_FSNativeAdmission

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedDispatcher
open IDHostCircuit FDHRuntimeWires ShamirRoot Cascade.PacketChain
open Foundations.FSNativeAdmission

theorem solution  (R : Relation) (C : Machine) (T : ℕ) (correct : Decides R C T) :
    Admission R (checker C T).M T := by
  classical
  exact FSNativeAdmission.admission R C T correct
