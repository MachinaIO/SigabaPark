import Definitions.Def_Foundations_SaltedNativeCost

open Foundations Foundations.SaltedNativeCost SigabaNeo SaltedNativeSecurity

theorem Foundations.SaltedNativeCost.native_reducer_uniform : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (s : Impl Signature.sig) (A : Machine 1),
    (reducer p h s A).cost ≤ c*(bound p+(p.msgLens.toList.map (·+11)).sum+
      TCRHash.cost h+Signature.cost s+A.cost+1)^e := by
  sorry
