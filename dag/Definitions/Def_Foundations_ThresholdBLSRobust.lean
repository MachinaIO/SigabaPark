import Definitions.Def_Foundations_ThresholdBLSShamir

/-! Accurate blaming and zero consistency advantage for all proposed share vectors. -/
namespace Foundations.ThresholdBLSRobust
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSpan
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {I S R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
variable [AddCommGroup R] [Module (F P) R] [Fintype R]

theorem consistent (owner : I → S) (mat : I → ThresholdSpanSharing.Form (F P) R) (J : Finset S)
    (qualified : ThresholdSpanSharing.accepts mat (rows owner J)) :
    ∃ w : rows owner J → F P,∀ x r h ss,
    let pk := fun i => P.val.g2 (mat i (x,r)).val
    (∀ faults,combine P owner J pk h ss w=.inl faults →
      ∀ j∈faults,∃ i,owner i=j ∧ ss i≠sign P (mat i (x,r)) h) ∧
    (∀ s,combine P owner J pk h ss w=.inr s → verify P (P.val.g2 x.val) h s) := by
  obtain ⟨w,hw⟩ := authorized P owner mat J qualified
  refine ⟨w,?_⟩
  intro x r h ss pk
  have law := hw x r h ss
  change combine P owner J pk h ss w =
    (if (bad P owner J pk h ss).Nonempty then .inl _ else .inr _) at law
  constructor
  · intro faults hf j hj
    rw [law] at hf
    split at hf
    · cases hf
      exact ((blame_law P owner J _ h ss j).1 hj).2
    · cases hf
  · intro s hs
    rw [law] at hs
    split at hs
    · cases hs
    · cases hs;exact (verify_key P x h _).2 rfl

noncomputable def challenge {N : ℕ} (p : Shamir.Params (F P) (Fin N)) (x : F P)
    (r : Fin p.threshold → F P) (proposal : F P × Finset (Fin N) × (Fin N → W)) : Bool := by
  classical
  let (h,J,ss) := proposal
  exact if qualified : Shamir.authorized p J then
    let a := fun j => ThresholdBLSShamir.matrix P p j (x,r)
    let pk := fun i => P.val.g2 (a i).val
    let w := (ThresholdBLSShamir.combine P p J qualified).choose
    match combine P id J pk h ss (fun j => w ⟨j, (Finset.mem_filter.mp j.property).2⟩) with
    | .inl _ => false
    | .inr s => !decide (verify P (P.val.g2 x.val) h s)
  else false

theorem zero {N : ℕ} (p : Shamir.Params (F P) (Fin N)) (x : F P) (r : Fin p.threshold → F P)
    (A : PMF (F P × Finset (Fin N) × (Fin N → W))) :
    A.map (challenge P p x r)=PMF.pure false := by
  classical
  have all (y : F P × Finset (Fin N) × (Fin N → W)) : challenge P p x r y=false := by
    obtain ⟨h,J,ss⟩ := y
    dsimp only [challenge]
    split
    next qual =>
      let a := fun j => ThresholdBLSShamir.matrix P p j (x,r)
      let w := (ThresholdBLSShamir.combine P p J qual).choose
      have rwgt := (ThresholdBLSShamir.combine P p J qual).choose_spec x r
      have eqr : rows id J=J := by ext;simp [rows]
      have coeff : ∑ j : rows id J,w ⟨j,(Finset.mem_filter.mp j.property).2⟩*a j=x := by
        let e : rows id J ≃ J := ⟨fun j => ⟨j,(Finset.mem_filter.mp j.property).2⟩,fun j => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
        exact (e.sum_comp (fun j => w j*a j)).trans rwgt
      rw [combine_law P id J a x h ss _ coeff]
      by_cases hit : (bad P id J (fun i => P.val.g2 (a i).val) h ss).Nonempty <;> simp [hit,verify_key]
    next => rfl
  rw [show challenge P p x r=fun _ => false from funext all]
  exact PMF.map_const ..

end Foundations.ThresholdBLSRobust
