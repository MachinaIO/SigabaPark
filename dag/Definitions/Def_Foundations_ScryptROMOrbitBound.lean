import Definitions.Def_Foundations_ScryptROMOrbit
import Mathlib.Data.FinEnum
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.Product.Event

/-! # Probability of a self-indexing Scrypt trajectory
The two endpoint residues are independent for an independent tuple. Replacing that
tuple by the actual random-function trajectory costs at most the birthday term
and the probability of revisiting the fixed initial input. -/
namespace Foundations.ScryptROMOrbit
open Cslib.Probability.PMF ScryptParallelROM

noncomputable def chance {X : Type} (μ : PMF X) (E : Set X) := (μ.toOuterMeasure E).toReal

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

private theorem fresh {d : ℕ} {x : X} {w : Fin d → X} (inj : Function.Injective w)
    (miss : ¬ ∃ i, w i=x) : Function.Injective (previous x w) := by
  intro i j hij
  unfold previous at hij
  split at hij <;> split at hij
  · apply Fin.ext; omega
  · exact (miss ⟨_,hij.symm⟩).elim
  · exact (miss ⟨_,hij⟩).elim
  · have he := congrArg Fin.val (inj hij)
    apply Fin.ext; dsimp at he; omega

theorem trajectory_bound (x : X) (d : ℕ) (E : Set (Fin d → X)) :
    chance (uniformOfFintype (Fin d → X)) E ≤
      chance ((uniformOfFintype (X → X)).map (orbit x d)) E +
        (d.choose 2 + d : ℕ) / (Fintype.card X : ℝ) := by
  classical
  let μ := uniformOfFintype (Fin d → X)
  let ν := (uniformOfFintype (X → X)).map (orbit x d)
  let collision : Set (Fin d → X) := {w | ¬Function.Injective w}
  let hit : Set (Fin d → X) := {w | ∃ i, w i=x}
  have bound : chance μ E ≤ chance ν E + chance μ collision + chance μ hit := by
    simp only [chance,toOuterMeasure_apply_toReal,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    by_cases e : w ∈ E <;> by_cases c : w ∈ collision <;> by_cases h : w ∈ hit <;>
      simp only [e,c,h,ite_true,ite_false] <;> try positivity
    all_goals first | (have hc : Function.Injective w := Classical.not_not.mp c
                       have ht : ¬ ∃ i, w i=x := h
                       have eq : ν w = μ w := mass x d w (fresh hc ht)
                       rw [eq]; simp) |
      linarith [ENNReal.toReal_nonneg (a:=ν w),ENNReal.toReal_nonneg (a:=μ w)]
  have c := iid_not_injective_le_of_mass_le (uniformOfFintype X) d
    (bound:=(Fintype.card X : ℝ)⁻¹) (by intro a; simp [uniformOfFintype_apply])
  rw [iid_uniformOfFintype] at c
  have h := toOuterMeasure_pi_exists_le (fun _ : Fin d => uniformOfFintype X) (fun _ => {x})
  rw [pi_uniformOfFintype] at h
  simp only [PMF.toOuterMeasure_apply_singleton,uniformOfFintype_apply,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  change chance μ hit ≤ _ at hr
  change chance μ collision ≤ _ at c
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv] at hr
  change chance μ E ≤ chance ν E + _
  push_cast
  rw [div_eq_mul_inv,add_mul]
  linarith

/-- Joint probability of restrictions on two distinct independent coordinates. -/
theorem endpoints {d : ℕ} (i j : Fin d) (hne : i≠j) (A B : Set X) :
    chance (uniformOfFintype (Fin d → X)) {w | w i ∈ A ∧ w j ∈ B} =
    chance (uniformOfFintype X) A * chance (uniformOfFintype X) B := by
  classical
  let e : Bool ↪ Fin d := ⟨fun b => if b then j else i,by
    intro a b eq; cases a <;> cases b <;> simp_all⟩
  let E := fun b : Bool => if b then B else A
  have law := uniformOfFintype_pi_map_comp_embedding (α:=X) e
  have h := toOuterMeasure_pi_forall (fun _ : Bool => uniformOfFintype X) E
  rw [pi_uniformOfFintype,← law,PMF.toOuterMeasure_map_apply] at h
  have eq : ((fun (f : Fin d → X) b => f (e b)) ⁻¹' {u | ∀ b, u b ∈ E b}) =
      {w | w i ∈ A ∧ w j ∈ B} := by
    ext w
    change (∀ b, w (e b) ∈ E b) ↔ _
    rw [Bool.forall_bool]; change (_ ∈ A ∧ _ ∈ B) ↔ _; rfl
  rw [eq,Fintype.prod_bool] at h
  unfold chance
  simpa [E,ENNReal.toReal_mul,mul_comm] using congrArg ENNReal.toReal h

theorem success (n d : ℕ) (hd : 2≤d) :
    chance (uniformOfFintype (Word n)) {v | v.toNat%(d+1)=1} *
        chance (uniformOfFintype (Word n)) {v | v.toNat%(d+1)=d} ≤
    chance (uniformOfFintype (Word n → Word n)) {h | (oneQuery n).eval h = scrypt h 0 d} +
        (d.choose 2+d : ℕ)/(2:ℝ)^n := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨d-1,by omega⟩
  let A := {v : Word n | v.toNat%(d+1)=1}
  let B := {v : Word n | v.toNat%(d+1)=d}
  let E := {w : Fin d → Word n | w i ∈ A ∧ w j ∈ B}
  rw [← endpoints i j (by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; omega) A B]
  have h := trajectory_bound (0 : Word n) d E
  apply h.trans
  apply add_le_add
  · unfold chance
    rw [PMF.toOuterMeasure_map_apply]
    apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    apply MeasureTheory.measure_mono
    intro f hf
    obtain ⟨first,last⟩ := hf
    change (f^[0+1] 0).toNat%(d+1)=1 at first
    change (f^[d-1+1] 0).toNat%(d+1)=d at last
    rw [show d-1+1=d by omega] at last
    exact (fixed_point n d f (by omega) first last).1
  · have card : Fintype.card (Word n) = 2^n := Fintype.card_congr (⟨BitVec.toFin,BitVec.ofFin,by intro z; simp,by intro z; simp⟩ : Word n ≃ Fin (2^n)) |>.trans (Fintype.card_fin _)
    simp [card]

end Foundations.ScryptROMOrbit
