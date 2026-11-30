import Definitions.Def_Foundations_GQIDStageCost

open SigabaNeo Cslib Foundations
open Foundations.GQIDPassiveTape

/-- One polynomial bounds all five GQ identification machine costs and the public simulator, including finite sampling precision. -/
theorem solution : ∃ K d : ℕ, ∀ (p : ID.Params) k h n e s,
    ID.cost (GQIDImpl.impl p k h n e s)+(sampler (ID.paramsWord p).length k h n e s).M.cost ≤
      K*((ID.paramsWord p).length+k+h+s+1)^d := by
  exact Foundations.GQIDStageCost.uniform 
