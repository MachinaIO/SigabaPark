import Definitions.Def_Foundations_ParallelRuntimeTag

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelOffsetRelay (word)
open ParallelMessageTag (address)
open ParallelRuntimeFold (cap)
open ParallelRuntimeStages (first finish next)
open Foundations.ParallelRuntimeTag

theorem solution {p L : ℕ} [NeZero p] (w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (k : ZMod p) (H E : Machine) (f : Block w → Block n)
    (g : Block n → Block n)
    (hashLaw : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y))))
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (q : ParallelMACGame.Msg p L) :
    let xs := (positions q).toList
    (machine w n p k.val L H E).run (xs.flatMap (packet w index)) =
      PMF.pure (PRF.funWord (g (ParallelMACGame.hash (f ∘ address w index k) q))) := by
  exact Foundations.ParallelRuntimeTag.law w n hw room index k H E f g hashLaw outer q
