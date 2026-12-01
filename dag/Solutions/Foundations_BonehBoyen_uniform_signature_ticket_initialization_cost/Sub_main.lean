import Definitions.Def_Foundations_BonehBoyenSetupCost

namespace Foundations.BonehBoyen.SetupCost
open SigabaNeo Cslib ShamirRoot PuncturedPoints RSAHashWires RSAHashStages MerkleBounds

theorem _root_.solution : ∃ K d : ℕ,∀ i : Input,
    (SigningSetup.stage i.P i.d i.n i.bb i.swap i.cs i.δ i.E).M.cost≤K*(size i+1)^d :=
  Foundations.BonehBoyen.SetupCost.uniform 
end Foundations.BonehBoyen.SetupCost
