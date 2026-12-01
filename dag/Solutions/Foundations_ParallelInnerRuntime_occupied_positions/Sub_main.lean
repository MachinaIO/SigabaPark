import Definitions.Def_Foundations_ParallelInnerRuntime

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open ParallelRuntimeVector (host bytes)
open ParallelRuntimeQuery (W)
open Foundations.ParallelInnerRuntime

theorem solution {p L : ℕ} [NeZero p] (w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : ZMod p) (f : PrefixCBCExpansion.Block w → PrefixCBCExpansion.Block n) (q : ParallelMACGame.Msg p L) :
    let xs := (HashIndexedXor.positions q).toList
    let g := fun y => PRF.funWord (f (PRF.wordFun w y))
    bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p k.val) L (xs.flatMap (ParallelRuntimeTag.packet w idx)) =
      xs.flatMap (fun z => PRF.funWord (f (ParallelMessageTag.address w idx k z))) := by
  exact Foundations.ParallelInnerRuntime.canonical w n hw room idx k f q
