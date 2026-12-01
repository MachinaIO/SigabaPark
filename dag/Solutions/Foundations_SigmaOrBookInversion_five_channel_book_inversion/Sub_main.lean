import Definitions.Def_Foundations_SigmaOrBookInversion

open Classical
open Foundations
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI
open Foundations.SigmaOrBookInversion

/-- Boneh–Shoup, Theorem 19.22. The left side is the original active identification experiment after honest key generation. The inverter receives one independently drawn public challenge, generates the other key, probes using its known witness, and forks the actual five-channel source on two challenges. -/
theorem solution {R : Relation} {p : Params} {V : Interface} {T Z : Type}
    [AddCommGroup (Chal p.chalLen)]
    (P : SigmaCompose.Protocol (Chal p.chalLen) R.X R.Y T Z) (sound : P.Sound)
    (rel : ∀ x y,P.rel x y ↔ R.rel x y)
    (a : Branch R p V) (zk : SpecialHVZK R p V.impl) (keys : PMF (R.X × R.Y))
    (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (codec : Codec (Chal p.chalLen) (T × T) (Chal p.chalLen × Z × Z)) (enc : codec.enc=List.ofFn)
    (d : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → (List Bool))
    (gen : ID.gen d I=SigmaOrActiveKeys.keys keys (relation R R).encY secret)
    (prover : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws d I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
    (check : R.Y × R.Y → (List Bool) → Chal p.chalLen → (List Bool) → Bool) (keep : R.Y × R.Y → (List Bool) → (List Bool))
    (judge : ∀ y t c z,check y t c z=SigmaActiveObservation.reads (SigmaCompose.orP P P) codec y t c z)
    (verifier : ∀ y,IDDirectBridge.Laws d I p.chalLen ((relation R R).encY y) (keep y)
      (fun t c z => check y t (fun i => c.getD i.val false) z=true)) :
    let f := fun w y => SigmaNativeProbeCapture.sampled A (SigmaOrIDPublicView.publicInput R d y)
      (SigmaActiveRetirement.direct d I (secret w y))
    let ε := ((ID.exp d I .active A).map (fun v => v.2.won) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤
      (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal := by
  exact Foundations.SigmaOrBookInversion.reduction P sound rel a zk keys valid A codec enc d I secret gen prover check keep judge verifier
