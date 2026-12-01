import Definitions.Def_Foundations_ParallelLiveTag

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
open SigabaNeo.Lattices.Algo (val)
open Foundations.ParallelLiveTag

theorem solution {p L n : ℕ} [NeZero p] (w T : ℕ) (hw : 0<w) (hn : 0<n) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : W) (E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (outer : ∀ z,E.run (PRF.funWord z)=PMF.pure (PRF.funWord (g z))) (q : ParallelMACGame.Msg p L)
    (limit : ((HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)).length≤T) :
    let raw := (HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let inner := fun y => PRF.funWord (f (PRF.wordFun w y))
    oracle w p n L T E inner k (0,raw) ()=
      PMF.pure (PRF.funWord (g (ParallelMACGame.hash (f ∘ ParallelMessageTag.address w idx (val k : ZMod p)) q)),()) := by
  exact Foundations.ParallelLiveTag.reply w T hw hn room idx k E f g outer q limit
