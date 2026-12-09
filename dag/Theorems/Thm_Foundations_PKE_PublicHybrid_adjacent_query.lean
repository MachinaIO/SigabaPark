import Definitions.Def_Foundations_PKEPublicHybrid

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.PublicHybrid
open scoped ENNReal

theorem Foundations.PKE.PublicHybrid.adjacent_query (p : PKE.Params) (I : Impl PKE.sig) (pk : W) (A : Machine 1) (j : ℕ) (b : Bool) :
    A.runWith (relay p I pk j (ssOracle p I b pk)) (view p pk) (rel j 0) =
    (A.runWith (hybrid p I (j+if b then 1 else 0) pk) (view p pk) 0).map
      fun r => (r.1,rel j r.2) := by
  sorry
