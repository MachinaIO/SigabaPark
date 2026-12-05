import Definitions.Def_Foundations_ParallelSampledPorts

open SigabaNeo Cslib Foundations Foundations.PrefixCBCExpansion Foundations.HashIndexedXor Foundations.ParallelSampledPorts Foundations.ParallelPortTape SigabaNeo.Lattices.Algo

theorem Foundations.ParallelSampledPorts.canonical_reply {p L n : ℕ} [NeZero p] (w : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : W) (f : Block w → Block n) (g : Block n → Block n)
    (q : ParallelMACGame.Msg p L) :
    let raw := (positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let v := fun y => PRF.funWord (f (PRF.wordFun w y))
    answer w p n L (ParallelOuterCache.ports n g v) k raw =
      PRF.funWord (g (ParallelMACGame.hash (f ∘ ParallelMessageTag.address w idx (val k : ZMod p)) q)) := by
  sorry
