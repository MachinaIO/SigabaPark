import Definitions.Def_Foundations_SigmaStoredOrFork

/-! Guess the side of the *returned native witness*. The physical extractor
uses the verifier log and the two private replay passes. The input distribution
includes the concurrent private probe with either planted witness. -/
namespace Foundations.SigmaStoredOrSide
open SigabaNeo Cslib SigmaProtocol SigmaAndABI SigmaAndClosed SigmaOrClosedABI
open SigmaOrClosedProbe (J)
abbrev Word := List Bool
noncomputable def results (R : Relation) (p : Params) (V : Interface) (A : Machine 1) (L : ℕ)
    (views : PMF ((R.Y × R.Y) × Word)) :=
  views.bind fun v => ((IDHostRandom.machine (IDHostWitness.build A 1 p.chalLen L (J R p V))).run
    (encodeTuple [v.2,paramsWord (relation R R) p,(relation R R).encY v.1])).map (v.1,·)
open Classical in
noncomputable def label (R : Relation) (v : (R.Y × R.Y) × Word) : Option Bool :=
  if (relation R R).IsWitWord v.2 v.1 then some (v.2.headD false) else none
open Classical in
theorem correct (R : Relation) (y : R.Y × R.Y) (w : Word) (b : Bool) (h : label R (y,w)=some b) :
    R.IsWitWord w.tail (if b then y.1 else y.2) := by
  unfold label at h
  split at h
  next good =>
    obtain ⟨x,rfl,hx⟩ := good
    cases x with
    | inl x =>
      cases Option.some.inj h
      exact ⟨x,rfl,hx⟩
    | inr x =>
      cases Option.some.inj h
      exact ⟨x,rfl,hx⟩
  next => contradiction
open Classical in
private theorem labels (R : Relation) (y : R.Y × R.Y) (D : PMF Word) :
    (D.map (fun w => (label R (y,w)).isSome))=D.map (fun w => decide ((relation R R).IsWitWord w y)) := by
  apply Probability.PMF.map_congr_on_support
  intro w _
  by_cases yes : (relation R R).IsWitWord w y <;> simp [label,yes]
open Classical in
theorem separation {R : Relation} {p : Params} {V : Interface} (a : Branch R p V)
    (hv : SpecialHVZK R p V.impl) (sound : SpecialSound R p V.impl) (B : Machine 2) (A : Machine 1) (L : ℕ)
    (keys : PMF (R.X × R.Y)) (legal : ∀ k∈keys.support,R.rel k.1 k.2)
    (fit : ∀ s∈(SigmaOrActive.coins keys (fun x y => wiOutput (relation R R) p (J R p V) B x y) false).support,
      (encodeTuple [s.2,paramsWord (relation R R) p,(relation R R).encY s.1]).length≤L) :
    let views := SigmaOrActive.coins keys (fun x y => wiOutput (relation R R) p (J R p V) B x y)
    let ε := (IDNativeForkGame.game 1 (relation R R) p (J R p V) A (views false) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤
      (SigmaSelection.trial (fun b => results R p V A L (views b)) (label R) true true).toReal := by
  intro views ε
  have coin (b : Bool) : views b=views false := SigmaOrClosedProbe.hidden a hv B keys legal b
  have shared := SigmaSelection.independent_trial (fun b => results R p V A L (views b)) false
    (fun b => congrArg (results R p V A L) (coin b)) (label R) true
  have obs : (results R p V A L (views false)).map (fun o => (label R o).isSome)=
      IDSampledSecurity.invert 1 L (relation R R) p (J R p V) A (views false) := by
    unfold results IDSampledSecurity.invert
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext s
    exact labels R s.1 _
  rw [shared,obs,ENNReal.toReal_mul]
  have H := SigmaStoredOrFork.inversion a sound A L (views false) fit
  simp only [SigmaSelection.factor,ite_true,Fintype.card_bool,Nat.cast_ofNat,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤2)).trans_eq (div_eq_mul_inv ..)
end Foundations.SigmaStoredOrSide
