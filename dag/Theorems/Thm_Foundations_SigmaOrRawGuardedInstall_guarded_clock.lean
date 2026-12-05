import Definitions.Def_Foundations_SigmaOrRawGuardedInstall

namespace Foundations.SigmaOrRawGuardedInstall
open SigabaNeo Cslib ShamirRoot MerkleBounds IDHostCircuit SigmaActiveFiveGame
open SigmaOrRawPlanted (Args size port)
open SigmaOrRawClockRules

theorem guarded_clock : ∃ K d : ℕ,∀ a : Args,(machine a).cost≤K*(size a+1)^d := by
  sorry

end Foundations.SigmaOrRawGuardedInstall
