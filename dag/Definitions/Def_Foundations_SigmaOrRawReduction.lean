import Definitions.Def_Foundations_SigmaOrRawSide
/-! # OR identification security against the original active attacker
Theorem 19.22 with the native OR implementation and original five-channel
game. The key generator draws two independent keys and a hidden side. The
reduction plants the one-way challenge on that side and returns the payload
of the actual native extractor's output. -/
namespace Foundations.SigmaOrRawReduction
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaOrClosedABI SigmaAndClosed SigmaAndABI
open SigmaActiveVerdict (Check)
abbrev W := List Bool
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
attribute [local irreducible] SigmaOrClosedABI.implementation SigmaOrRawSide.game
private theorem constant {S : Type} (D : Bool → PMF S) (same : ∀ b,D b=D false) :
    (PMF.uniformOfFintype Bool).bind D=D false :=
  (congrArg (PMF.bind (PMF.uniformOfFintype Bool)) (funext same)).trans (PMF.bind_const ..)

private theorem hide {X Y S : Type} (gen : PMF (X × Y)) (probe : Sum X X → Y × Y → PMF S)
    (same : ∀ l∈gen.support,∀ r∈gen.support,probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2)) (b : Bool) :
    SigmaOrActive.coins gen probe b=SigmaOrActive.coins gen probe false := by
  cases b with
  | false => rfl
  | true =>
    simp only [SigmaOrActive.coins,SigmaOrActive.start,SigmaOrActive.place,PMF.bind_map,Function.comp_def,ite_true,
      Bool.false_eq_true,ite_false]
    conv_lhs => rw [PMF.bind_comm]
    apply PMF.bind_congr_on_support;intro l hl
    apply PMF.bind_congr_on_support;intro r hr
    rw [same r hr l hl]

noncomputable def probe (R : Relation) (A : Machine 5) (d : ID.Params) (I : Impl ID.sig)
    (secret : Sum R.X R.X → R.Y × R.Y → W) : SigmaOrRawSide.Probe R A :=
  fun w y => SigmaNativeProbeCapture.sampled A (IDClosedRewind.input d ((relation R R).encY y))
    (SigmaActiveRetirement.direct d I (secret w y))

open Classical in
noncomputable def check (R : Relation) (p : Params) (V : Interface) (y : R.Y × R.Y) : Check p.chalLen :=
  fun t c z => decide (Accepting (R:=relation R R) p (SigmaOrClosedProbe.J R p V) y t (List.ofFn c) z)

open Classical in
private theorem joint {R : Relation} {p : Params} (J : Impl sig)
    (ss : SpecialSound (relation R R) p J) (hv : SpecialHVZK (relation R R) p J)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (d : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → W)
    (gen : ID.gen d I=SigmaOrActiveKeys.keys keys (relation R R).encY secret)
    (prover : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws d I (secret w y)
      (relation R R) p J w y)
    (F : R.Y × R.Y → Check p.chalLen)
    (law : ∀ y t c z,F y t c z=true ↔ Accepting (R:=relation R R) p J y t (List.ofFn c) z)
    (keep : R.Y × R.Y → W → W)
    (verifier : ∀ y,IDDirectBridge.Laws d I p.chalLen ((relation R R).encY y) (keep y)
      (Accepting (R:=relation R R) p J y)) (A : Machine 5) :
    let ε := ((ID.exp d I .active A).map (fun v => v.2.won) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤ (SigmaOrRawSide.game R p J A F
      keys (probe R A d I secret) true).toReal := by
  intro ε
  let f := probe R A d I secret
  have shared (b) : SigmaOrActive.coins keys f b=SigmaOrActive.coins keys f false := by
    apply hide
    intro l hl r hr
    exact SigmaActiveRetirement.private_view (R:=relation R R) p J hv d I (secret (.inl l.1) (l.2,r.2)) (secret (.inr r.1) (l.2,r.2))
      (.inl l.1) (.inr r.1) (l.2,r.2) (prover _ _ (valid l hl)) (prover _ _ (valid r hr))
      (valid l hl) (valid r hr) A _
  let test := fun y s => (PMF.uniformOfFintype (Chal p.chalLen)).map fun c => (SigmaActiveRawPass.read A (F y) s c).ok
  have eq := SigmaOrActiveKeys.experiment keys (relation R R).encY secret d I A gen f test (by
    intro k _
    exact SigmaActiveRawPass.game d I _ _ A (keep k.2) (F k.2) _ (verifier k.2) (law k.2))
  have same : (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys f)=SigmaOrActive.coins keys f false :=
    constant (SigmaOrActive.coins keys f) shared
  have once : (ID.exp d I .active A).map (fun v => v.2.won)=
      SigmaActiveRawFork.once A F (SigmaOrActive.coins keys f false) :=
    eq.trans (congrArg (fun D => D.bind fun v => test v.1 v.2) same)
  let score := fun D : PMF Bool => ((D true).toReal^2-(D true).toReal/2^p.chalLen)/2
  have amount := SigmaOrRawSide.lower R p J ss A F keys f
    (fun y t c z => (law y t c z).mp) shared
  exact (congrArg score once).le.trans amount


open Classical in
theorem reduction {R : Relation} {p : Params} {V : Interface}
    (branch : Branch R p V) (sound : SpecialSound R p V.impl) (zk : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2)
    (d : ID.Params) (I : Impl ID.sig) (secret : Sum R.X R.X → R.Y × R.Y → W)
    (gen : ID.gen d I=SigmaOrActiveKeys.keys keys (relation R R).encY secret)
    (prover : ∀ w y,(relation R R).rel w y → SigmaActiveRetirement.Laws d I (secret w y)
      (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
    (keep : R.Y × R.Y → W → W)
    (verifier : ∀ y,IDDirectBridge.Laws d I p.chalLen ((relation R R).encY y) (keep y)
      (Accepting (R:=relation R R) p (SigmaOrClosedProbe.J R p V) y)) (A : Machine 5) :
    let ε := ((ID.exp d I .active A).map (fun v => v.2.won) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤ (SigmaOrRawSide.game R p (SigmaOrClosedProbe.J R p V) A (check R p V)
      keys (probe R A d I secret) true).toReal :=
  joint (SigmaOrClosedProbe.J R p V) (SigmaOrClosedSound.sound branch branch sound sound)
    (SigmaOrClosedSecurity.hvzk branch branch zk zk) keys valid d I secret gen prover (check R p V) (fun _ _ _ _ => decide_eq_true_iff) keep verifier A
end Foundations.SigmaOrRawReduction
