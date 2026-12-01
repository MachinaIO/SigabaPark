import Definitions.Def_Foundations_OPRFReceiverPublicWidth

open Foundations Foundations.OPRFReceiverWidthCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GQCost MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires OPRFReceiverAssembly OPRFReceiverSetup OPRFReceiverArithmetic
open OPRFReceiverMachineCost

theorem solution : ∃ K d : ℕ,∀ i : Inputs,
    (OPRFReceiverAssembly.machine i.k i.w i.p i.q i.g i.u i.bits i.L).cost ≤ K*(size i+1)^d := by
  exact Foundations.OPRFReceiverWidthCost.uniformWidth
