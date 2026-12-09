import Definitions.Def_Foundations_SigmaOrPrivateInversion

/-! Theorem 19.22. The public final transcript is read from the same
five-channel source configuration that was stopped during private probing. -/
set_option maxHeartbeats 800000
namespace Foundations.SigmaOrPublicComparison
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeProbeCapture SigmaNativeFinalResume
open SigmaAndABI SigmaAndClosed SigmaOrClosedABI
open Classical in
noncomputable def won {C X Y T Z : Type} (P : SigmaCompose.Protocol C X Y T Z)
    (A : Machine 5) (codec : Codec C T Z) (check : Y → List Bool → C → List Bool → Bool)
    (y : Y) (s : Option (Saved A)) (c : C) : Bool := match s with
  | none => false
  | some k =>
    let r := play A k codec.enc (check y) c
    let t := r.2.head?.bind codec.commit
    let z := r.1.2.response.bind codec.response
    t.isSome && z.isSome && decide (P.accept y (t.getD codec.t0) c (z.getD codec.z0))
theorem observe {C X Y T Z : Type} (P : SigmaCompose.Protocol C X Y T Z)
    (A : Machine 5) (codec : Codec C T Z) (check : Y → List Bool → C → List Bool → Bool)
    (y : Y) (s : Option (Saved A)) (h : Fin 1 → C) :
    (SigmaImpersonation.run P (SigmaSingleActive.final A codec check) (y,s) h).1.isSome=won P A codec check y s (h 0) := by
  classical
  have hc : h=fun _ => h 0 := funext fun i => congrArg h (Subsingleton.elim i 0)
  cases s with
  | none => simp [SigmaImpersonation.run,SigmaSingleActive.final,won]
  | some k =>
    rw [hc]
    let a := adapter A (fun (k : Saved A) (_ : Y) => k) codec check
    change (SigmaImpersonation.run P a (y,k) (fun _ => h 0)).1.isSome=_
    have law := observation P A (fun (k : Saved A) (_ : Y) => k) codec check y k (h 0)
    apply Bool.eq_iff_iff.mpr
    simpa [won,a,Option.isSome_iff_exists,Subsingleton.elim (α:=Fin 1) _ 0,and_assoc] using law
noncomputable def probe {R : Relation} (p : Params) (V : Interface) (A : Machine 5) (input : R.Y × R.Y → List Bool)
    (w : Sum R.X R.X) (y : R.Y × R.Y) :=
  (uniformWord A.time).bind fun bits =>
    (ProbOracleComp.runWith (wiOracle (relation R R) p (SigmaOrClosedProbe.J R p V) w y)
      (ProbOracleComp.simulate (SigmaActiveRetirement.handler p) (scan A (input y) bits (A.machine.initialConfig (input y)))) []).map Prod.fst
noncomputable def publicRun {C X Y T Z : Type} [Fintype C] [Nonempty C] (P : SigmaCompose.Protocol C X Y T Z)
    (A : Machine 5) (codec : Codec C T Z) (check : Y → List Bool → C → List Bool → Bool) (D : PMF (Y × Option (Saved A))) :=
  D.bind fun z => (PMF.uniformOfFintype (Fin 1 → C)).map fun h => won P A codec check z.1 z.2 (h 0)
theorem compare {R : Relation} {p : Params} {V : Interface} {C T Z : Type}
    [AddCommGroup C] [Fintype C] [DecidableEq C] (P : SigmaCompose.Protocol C R.X R.Y T Z)
    (sound : P.Sound) (rel : ∀ x y,P.rel x y ↔ R.rel x y) (a : Branch R p V) (hs : SpecialHVZK R p V.impl)
    (keys : PMF (R.X × R.Y)) (valid : ∀ k∈keys.support,R.rel k.1 k.2) (A : Machine 5)
    (input : R.Y × R.Y → List Bool) (codec : Codec C (T × T) (C × Z × Z))
    (check : R.Y × R.Y → List Bool → C → List Bool → Bool) :
    let f := probe (R:=R) p V A input
    let D := (PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys f)
    let ε := (publicRun (SigmaCompose.orP P P) A codec check D true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P (SigmaSingleActive.final A codec check) keys f true).toReal := by
  intro f D ε
  have wi (l r : R.X × R.Y) (hl : P.rel l.1 l.2) (hr : P.rel r.1 r.2) :
      f (.inl l.1) (l.2,r.2)=f (.inr r.1) (l.2,r.2) := by
    apply congrArg (PMF.bind (uniformWord A.time))
    funext bits
    exact SigmaConcurrent.run_eq (R:=relation R R) p (SigmaOrClosedProbe.J R p V) (Sum.inl l.1) (l.2,r.2) (SigmaOrClosedSecurity.hvzk a a hs hs) (Sum.inr r.1) ((rel _ _).mp hl) ((rel _ _).mp hr) _ [] (by simp)
  have law := SigmaOrActive.honest_inversion P (SigmaSingleActive.final A codec check) keys f sound
    (fun k hk => (rel _ _).mpr (valid k hk)) wi
  have eq : Forking.accept D (SigmaImpersonation.run (SigmaCompose.orP P P) (SigmaSingleActive.final A codec check))=
      publicRun (SigmaCompose.orP P P) A codec check D := by
    apply congrArg (PMF.bind D)
    funext z
    simp only [←PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext h
    exact congrArg PMF.pure (observe _ _ _ _ _ _ _)
  dsimp only at law
  dsimp only [ε]
  rw [←eq]
  exact law
end Foundations.SigmaOrPublicComparison
