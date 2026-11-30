import Definitions.Def_Foundations_CBCWireCodec

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (wire width)
open Foundations.CBCWireCodec

theorem solution {n L : ℕ} (hn : 0<n) (q : W) :
    (∃ a : CBCInput n L,wire a=q) ↔ q≠[] ∧ CBCVariableGate.admits n L q.length := by
  exact Foundations.CBCWireCodec.exists_wire hn q
