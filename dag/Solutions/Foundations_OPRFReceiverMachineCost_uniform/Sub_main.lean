import Definitions.Def_Foundations_OPRFReceiverMachineCost

open Foundations Foundations.OPRFReceiverMachineCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GQCost MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires OPRFReceiverAssembly OPRFReceiverSetup OPRFReceiverArithmetic

theorem solution : ∃ K d : ℕ,∀ i : Inputs,
    (OPRFReceiverAssembly.machine i.k i.w i.p i.q i.g i.u i.bits i.L).cost ≤ K*(components i+1)^d := by
  exact Foundations.OPRFReceiverMachineCost.total
