import Definitions.Def_Foundations_PKEPublicHybrid

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.PublicHybrid
open scoped ENNReal

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (A : Machine 1) :
    |outputsOne (oneChannelExp p I (cpaOracle p I) () false A) -
      outputsOne (oneChannelExp p I (cpaOracle p I) () true A)| ≤
    ∑ j ∈ Finset.range A.time, |outputsOne (exp p I j A)-outputsOne (exp p I (j+1) A)| := by
  exact Foundations.PKE.PublicHybrid.telescope p I A
