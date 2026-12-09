import Definitions.Def_Foundations_ThresholdVESSEndpointFieldCost

namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo Cslib MerkleBounds Cascade.PacketRoute
theorem hashVerifierF : Family (fun i D => SigmaParallel.stage
    (ThresholdVESSHashVerifier.machine i.P i.k i.d i.w i.b D i.rows i.workspace i.hash.outLen i.x)) := by
  intro g hg
  exact useBound ((carryF VESSHashRoutesRequestP pubHash (chainF VESSHashRoutesSpreadP
    (chainF VESSHashRoutesDecisionP (firstF (fixedF (fun i => SigmaParallel.stage
      (ThresholdVESSBoardCheck.check i.P i.k i.d i.w i.b i.x)) checkP))))) g hg)

theorem verifier_uniform : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalVerifier.machine i.P i.k i.d i.w i.b i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c * (size i + 1)^k := by
  have chooseF : Family (fun i D => if ThresholdVESSSaltedCompleteness.cap i.N i.k i.d i.w i.b i.salt ≤ i.hash.maxInput
      then ThresholdVESSMalformedRoutes.branch D else ThresholdVESSTotalVerifier.forceBad D) := by
    intro g hg
    apply ((VESSMalformedRoutesBranchP g hg).add (VESSTotalVerifierForceBadP g hg)).of_le
    intro i
    dsimp only
    split <;> omega
  exact useBound ((chainF parseF (chainF VESSMalformedRoutesAssembleP (chainF (firstF eqF)
    (chainF chooseF (branchF hashVerifierF (chainF boundedHash VESSMalformedRoutesRejectP)))))) _ capP)
end Foundations.ThresholdVESSEndpointCost
