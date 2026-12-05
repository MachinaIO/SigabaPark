import Definitions.Def_Foundations_PKEPublicCPA

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.PublicCPA Foundations.PKE.PublicEmbedding
open scoped ENNReal

theorem solution (p : Params) (I : Impl sig) (A : Machine 1) :
    |outputsOne (oneChannelExp p I (cpaOracle p I) () false A) -
      outputsOne (oneChannelExp p I (cpaOracle p I) () true A)| ≤
      ∑ j ∈ Finset.range A.time, gap p I (reduction p I A j) := by
  exact Foundations.PKE.PublicCPA.advantage p I A
