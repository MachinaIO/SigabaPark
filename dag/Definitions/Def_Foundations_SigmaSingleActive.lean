import Definitions.Def_Foundations_SigmaNativeProbeCapture

/-! A single source machine supplies both the concurrent probing phase and
the final impersonation. The final strategy resumes the captured configuration
of that same machine, including the unconsumed private bits. -/
namespace Foundations.SigmaSingleActive
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeFinalResume SigmaNativeProbeCapture
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI

noncomputable def final {C T Z Y : Type} (A : Machine 5) (codec : Codec C T Z)
    (check : Y → List Bool → C → List Bool → Bool) :
    SigmaImpersonation.Adversary C Y T Z (Option (Saved A)) 1 where
  commit saved y j v := match saved with
    | none => codec.t0
    | some s => (adapter A (fun (s : Saved A) (_ : Y) => s) codec check).commit s y j v
  finish saved y v := match saved with
    | none => (false,0,codec.z0)
    | some s => (adapter A (fun (s : Saved A) (_ : Y) => s) codec check).finish s y v
noncomputable def orProbe {R : Relation} (p : Params) (V : Interface) (A : Machine 5)
    (input : R.Y × R.Y → List Bool) (w : Sum R.X R.X) (y : R.Y × R.Y) :=
  sampled A (input y) (wiOracle (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
theorem inversion {R : Relation} {p : Params} {V : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z)
    (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : Branch R p V) (hs : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (input : R.Y × R.Y → List Bool) (codec : Codec C (T × T) (C × Z × Z))
    (check : R.Y × R.Y → List Bool → C → List Bool → Bool) :
    let att := final A codec check
    let probe := orProbe p V A input
    let D := (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe)
    let ε := (Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) att) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P att keys probe true).toReal := by
  intro att probe D ε
  apply SigmaOrActive.honest_inversion
  · exact sound
  · intro k hk;exact (rel _ _).mpr (valid k hk)
  · intro l r hl hr
    exact hidden p _ (SigmaOrClosedSecurity.hvzk a a hs hs) A _ _ _ _
      ((rel _ _).mp hl) ((rel _ _).mp hr)
end Foundations.SigmaSingleActive
