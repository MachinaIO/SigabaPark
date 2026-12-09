import Definitions.Def_Foundations_IDDirectTransfer

open SigabaNeo Cslib Foundations
open Foundations.IDDirectBridge

/-- The probability of two real accepting responses to distinct challenges bounds the physical extractor success from below. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ℓ : ℕ) (keep : W → W)
    (good : W → W → W → Prop) (hl : Laws p I ℓ vk keep good) (A : Machine 3)
    (F : W → PMF Bool) (out : ∀ u c z d t, good u c z → good u d t → c≠d →
      F (encodeTuple [encodeTuple [c,z],encodeTuple [d,t]]) true=1) :
    twice p I vk sk A true≤feed p ℓ A vk F true := by
  exact Foundations.IDDirectBridge.transfer p I vk sk ℓ keep good hl A F out
