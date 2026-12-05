import Definitions.Def_Foundations_CBCWireReduction

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Crypto Turing GlueP GGMHM
open EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCWireCodec (codec)
open Foundations.CBCWireReduction

theorem solution (n L : ℕ) (A : Machine 1) (x : W) : (compiled n L A x).cost≤factor n L A x*A.cost := by
  exact Foundations.CBCWireReduction.cost n L A x
