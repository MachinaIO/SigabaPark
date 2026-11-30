import Definitions.Def_Foundations_CBCWireReduction

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Crypto Turing GlueP GGMHM
open EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCWireCodec (codec)
open Foundations.CBCWireReduction

theorem solution {n L : ℕ} (hn : 0<n) (A : Machine 1) (x y : W) (g : Block n → Block n) :
    (compiled n L A x).runWith (PRF.evalOracle n (PRF.applyFun g)) y () =
      A.runWith (outer (L:=L) hn (cbcMacFinite g)) x () := by
  exact Foundations.CBCWireReduction.law hn A x y g
