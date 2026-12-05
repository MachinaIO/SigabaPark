import Definitions.Def_Foundations_SigmaOrRawReduction

open Classical
open Foundations
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaOrClosedABI SigmaAndClosed SigmaAndABI
open SigmaActiveVerdict (Check)
open Foundations.SigmaOrRawReduction

/-- Theorem 19.22 with the native OR implementation and original five-channel game. The key generator draws two independent keys and a hidden side. The reduction plants the one-way challenge on that side and returns the payload of the actual native extractor's output. -/
theorem solution {R : Relation} {p : Params} {V : Interface}
    (branch : Branch R p V) (sound : SpecialSound R p V.impl) (zk : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (d : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → (List Bool))
    (gen : ID.gen d I=SigmaOrActiveKeys.keys keys (relation R R).encY secret)
    (prover : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws d I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
    (keep : R.Y × R.Y → (List Bool) → (List Bool))
    (verifier : ∀ y,IDDirectBridge.Laws d I p.chalLen ((relation R R).encY y) (keep y)
      (Accepting (R:=relation R R) p (SigmaOrClosedProbe.J R p V) y)) (A : Machine 5) :
    let ε := ((ID.exp d I .active A).map (fun v => v.2.won) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤ (SigmaOrRawSide.game R p (SigmaOrClosedProbe.J R p V) A (check R p V)
      keys (probe R A d I secret) true).toReal := by
  exact Foundations.SigmaOrRawReduction.reduction branch sound zk keys valid d I secret gen prover keep verifier A
