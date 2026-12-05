import Definitions.Def_Foundations_ROMModeMachine

open Foundations SigabaNeo ROMHashImpl ROMModeMachine

theorem Foundations.ROMModeMachine.domainSeparation_uniform (n m : ℕ) :
    ROMPRF.cost (secretPrefix (params n m)) = prefixCap (params n m) + 2*m + 1298 ∧
    ∀ (A : Machine 2) (input : ROM.Word), experiment n m A input = ROMDomain.ideal n m A input := by sorry
