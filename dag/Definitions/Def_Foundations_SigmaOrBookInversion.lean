import Definitions.Def_Foundations_SigmaOrActiveKeys

/-! # Five-channel OR identification implies inversion of one branch key
Boneh–Shoup, Theorem 19.22. The left side is the original active identification
experiment after honest key generation. The inverter receives one independently
drawn public challenge, generates the other key, probes using its known witness,
and forks the actual five-channel source on two challenges. -/
namespace Foundations.SigmaOrBookInversion
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI
abbrev W := List Bool
open Classical in
theorem reduction {R : Relation} {p : Params} {V : Interface} {T Z : Type}
    [AddCommGroup (Chal p.chalLen)]
    (P : SigmaCompose.Protocol (Chal p.chalLen) R.X R.Y T Z) (sound : P.Sound)
    (rel : ∀ x y,P.rel x y ↔ R.rel x y)
    (a : Branch R p V) (zk : SpecialHVZK R p V.impl) (keys : PMF (R.X × R.Y))
    (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (codec : Codec (Chal p.chalLen) (T × T) (Chal p.chalLen × Z × Z)) (enc : codec.enc=List.ofFn)
    (d : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → W)
    (gen : ID.gen d I=SigmaOrActiveKeys.keys keys (relation R R).encY secret)
    (prover : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws d I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
    (check : R.Y × R.Y → W → Chal p.chalLen → W → Bool) (keep : R.Y × R.Y → W → W)
    (judge : ∀ y t c z,check y t c z=SigmaActiveObservation.reads (SigmaCompose.orP P P) codec y t c z)
    (verifier : ∀ y,IDDirectBridge.Laws d I p.chalLen ((relation R R).encY y) (keep y)
      (fun t c z => check y t (fun i => c.getD i.val false) z=true)) :
    let f := fun w y => SigmaNativeProbeCapture.sampled A (SigmaOrIDPublicView.publicInput R d y)
      (SigmaActiveRetirement.direct d I (secret w y))
    let ε := ((ID.exp d I .active A).map (fun v => v.2.won) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤
      (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal := by
  intro f ε
  let post := fun y s => (PMF.uniformOfFintype (Fin 1 → Chal p.chalLen)).map
    (fun v => SigmaOrPublicComparison.won (SigmaCompose.orP P P) A codec check y s (v 0))
  have eq := SigmaOrActiveKeys.experiment keys (relation R R).encY secret d I A gen f post (by
    intro k _
    apply SigmaActiveObservation.game (SigmaCompose.orP P P) A codec enc check k.2 (judge k.2)
      d I _ _ (keep k.2) _ (verifier k.2)
    intro t c z
    have recover : (fun i : Fin p.chalLen => (List.ofFn c).getD i.val false)=c := by
      funext i
      simp [List.getD,i.isLt]
    rw [recover])
  have h := SigmaOrIDPublicView.compare P sound rel a zk keys valid A codec check d I secret prover
  change _ ≤ (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal
  change (ε^2-ε/2^p.chalLen)/2 ≤ _
  dsimp only [ε]
  rw [eq]
  simpa only [f,post,SigmaOrPublicComparison.publicRun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using h
end Foundations.SigmaOrBookInversion
