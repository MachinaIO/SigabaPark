import Definitions.Def_Foundations_GrayAlignedWire

open Foundations SigabaNeo Cslib Foundations.PrefixCBCExpansion Foundations.GrayParallelMAC Foundations.GrayChecksumGame Foundations.GrayAlignedWire

theorem Foundations.GrayAlignedWire.raw_block_evaluation {n L m : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hm : m≤L) (b : Fin m → Block n) (z : Block n) (g : Block n → Block n) :
    GrayParallelMAC.tag e X hn g (((List.ofFn b).map PRF.funWord).flatten++PRF.funWord z)=
      GrayAlignedMode.aligned e X g (occupied (L:=L) b,z) := by
  sorry
