import Definitions.Def_Foundations_SigChallengeIDInitializedCost
import Definitions.Def_Foundations_SigChallengeIDPublicCost
import Definitions.Def_Foundations_SigChallengeIDPublicGame
import Definitions.Def_Foundations_MACChallengeIDNativeGame

/-! # Uniform polynomial composition for the physical identification reductions -/
namespace Foundations.SigChallengeIDNativeCost
open SigabaNeo SigabaNeo.Tape Cslib MerkleBounds
open SigChallengeIDControlPorts (W)
variable {ι : Type} {size : ι → ℕ}

private theorem maximum {f g : ι → ℕ} (hf : Poly size f) (hg : Poly size g) :
    Poly size (fun i => max (f i) (g i)) := (hf.add hg).of_le fun _ => by omega

private theorem time_le {ops : ℕ} (M : Machine ops) : M.time≤M.cost := by unfold Machine.cost;omega

local macro "cert" : tactic => `(tactic|
  repeat' first
    | (with_reducible assumption)
    | (with_reducible exact MerkleBounds.const _)
    | (with_reducible apply Poly.add)
    | (with_reducible apply Poly.mul)
    | (with_reducible apply Poly.pow)
    | (with_reducible apply maximum))

set_option maxHeartbeats 4000000 in
theorem host (weak : Bool) (pw : ι → W) (n L R V N : ι → ℕ) (A : ι → Machine 5)
    (hp : Poly size (fun i => (pw i).length)) (hn : Poly size n) (hl : Poly size L)
    (hr : Poly size R) (hv : Poly size V) (hh : Poly size N) (ha : Poly size (fun i => (A i).cost)) :
    Poly size (fun i => (SigChallengeIDHostExecution.machine weak (pw i) (n i) (L i) (R i) (V i) (N i) (A i)).cost) := by
  let T i := (SigChallengeIDHostDriver.driver (A i) (R i) (V i) (N i)).time
  have ht : Poly size T := by
    apply Poly.of_le _ (fun i => (time_le _).trans (SigChallengeIDHostDriver.cost (A i) (R i) (V i) (N i)))
    simp only [QFetchU.factor];cert
  let B i := SigChallengeIDHostState.packetCap (T i) (n i)
  have hb : Poly size B := by dsimp only [B,SigChallengeIDHostState.packetCap,SigChallengeIDHostState.witnessCap];cert
  have hc : Poly size (fun i => SigChallengeIDInitializedCost.unitBound (pw i) (n i) (L i) (B i)) := by
    dsimp only [SigChallengeIDInitializedCost.unitBound,SigChallengeIDHostCertificate.component,
      SigChallengeIDHostFamily.localCount,SigChallengeIDSharedOpenPorts.bound,SigChallengeIDResponseCost.count,
      SigChallengeIDDispatchCost.count,SigChallengeIDResponsePort.bound,SigChallengeIDFinishCost.limit,
      SigChallengeIDFinishCost.budget,RejectionForward.work,MRoutine.queryTime,List.length_nil]
    cert
  apply Poly.of_le _ (fun i => SigChallengeIDInitializedCost.cost weak (pw i) (n i) (L i) (R i) (V i) (N i) (A i))
  change Poly size (fun i => _*(1+SigChallengeIDHostState.outputCap (pw i) (T i) (n i) (L i)+
    16*SigChallengeIDInitializedCost.unitBound (pw i) (n i) (L i) (B i))^20*
    (4*(V i+N i+QFetchU.factor 5 0 (R i)*(A i).cost+39)^7))
  dsimp only [SigChallengeIDHostState.outputCap,QFetchU.factor];cert

theorem cached (A : ι → Machine 2) (L cut : ι → ℕ) (ha : Poly size (fun i => (A i).cost))
    (hl : Poly size L) (hc : Poly size cut) :
    Poly size (fun i => (MACChallengeIDCachedMachine.machine (A i) (L i) (cut i)).cost) := by
  have ht := ha.of_le (fun i => time_le (A i))
  apply Poly.of_le _ (fun i => MACChallengeIDCachedCost.cost (A i) (L i) (cut i))
  dsimp only [MACChallengeIDCachedCost.bound,MACChallengeIDCachedCost.count,MACChallengeIDCachedMachine.budget,
    MACChallengeIDCachedOracle.cap,RejectionForward.work,MRoutine.queryTime];cert

theorem submission (A : ι → Machine 2) (L : ι → ℕ) (ha : Poly size (fun i => (A i).cost))
    (hl : Poly size L) : Poly size (fun i => (MACChallengeIDSubmit.machine (A i) (L i)).cost) := by
  have hat := ha.of_le (fun i => time_le (A i))
  have ht : Poly size (fun i => (MACChallengeIDSubmit.driver (A i)).time) := by
    apply Poly.of_le _ (fun i => (time_le _).trans ((OutQ.cost_outQuery_le (ThresholdOracleClock.machine (A i)) 1).trans
      (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost (A i)))))
    cert
  apply Poly.of_le _ (fun i => MACChallengeIDTerminalGame.cost (A i) (L i))
  dsimp only [MACChallengeIDTerminalGame.unitBound,RejectionForward.work,RejectionForward.prepCount,
    RejectionForward.cap,MRoutine.queryTime];cert

theorem publicVerifier (M : ι → Machine) (pw : ι → W) (skip V L : ι → ℕ) (A : ι → Machine 2)
    (hm : Poly size (fun i => (M i).cost)) (hp : Poly size (fun i => (pw i).length))
    (hs : Poly size skip) (hv : Poly size V) (hl : Poly size L) (ha : Poly size (fun i => (A i).cost)) :
    Poly size (fun i => (SigChallengeIDPublicMachine.machine (M i) (pw i) (skip i) (V i) (L i) (A i)).cost) := by
  have hat := ha.of_le (fun i => time_le (A i))
  have ht : Poly size (fun i => (SigChallengeIDPublicMachine.driver (A i) (V i)).time) := by
    apply Poly.of_le _ (fun i => (time_le _).trans ((InSubmit.cost_submit_le (ThresholdOracleClock.machine (A i)) (V i)).trans
      (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost (A i)))))
    dsimp only [InSubmit.subFactor];cert
  apply Poly.of_le _ (fun i => SigChallengeIDPublicCost.cost (M i) (pw i) (skip i) (V i) (L i) (A i))
  dsimp only [SigChallengeIDPublicCost.count,SigChallengeIDPublicCost.unitBound];cert

end Foundations.SigChallengeIDNativeCost
