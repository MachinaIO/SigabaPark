import Definitions.Def_Foundations_SigmaIndexedRoutePrice

namespace Foundations.SigmaIndexedClock
open SigabaNeo ShamirRoot MerkleBounds RSAHashStages RSAHashWires
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedRows SigmaOrRawClockRules
set_option maxHeartbeats 1200000 in
theorem uniform : ∃ K d : ℕ,∀ (c : Config) (r : ℕ),(SigmaIndexedReplay.machine c r).cost≤K*(size (c,r)+1)^d := by
  have orig : Poly size (fun x => SigmaAdaptiveOnlineCost.size x.1) := linear (fun x => by unfold size;omega)
  have resp : Poly size Prod.snd := linear (fun x => by unfold size;omega)
  let cv := fun a : Args => SigmaIndexedReplay.parser a.1 a.2
  have cvp : Poly size (fun a => SigmaAdaptiveOnlineCost.size (cv a)) :=
    (orig.add resp).of_le (fun a => by simp only [cv,SigmaIndexedReplay.parser,SigmaAdaptiveOnlineCost.size,SigmaAdaptiveQueueCost.size];omega)
  have keepP := substitute (z:=size) (sz:=SigmaAdaptiveOnlineCost.size) (fun c => (SigmaParsedReplay.keep c).bound)
    cv SigmaParsedReplayCost.keepPrice cvp
  have finalP := substitute (z:=size) (sz:=SigmaAdaptiveOnlineCost.size) (fun c => (SigmaAdaptiveOnline.machine c).cost) Prod.fst SigmaAdaptiveOnlineCost.uniform orig
  let route := fun a : Args => rearrange a.1 a.2
  let fin := fun a : Args => SigmaAdaptiveOnline.machine a.1
  let keep := fun a : Args => SigmaParsedReplay.keep (cv a)
  have after := chain (z:=size) (fun a => (route a).M) fin (stageCost route routing) finalP
  have all := chain (z:=size) (fun a => (keep a).M) (fun a => (route a).M.andThenLin (fin a)) (stageCost keep keepP) after
  obtain ⟨K,d,H⟩ := all
  exact ⟨K,d,fun c r => H (c,r)⟩
end Foundations.SigmaIndexedClock
