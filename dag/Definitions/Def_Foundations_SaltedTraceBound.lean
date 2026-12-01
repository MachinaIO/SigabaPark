import Definitions.Def_Foundations_SaltedTrace
import CslibFrontier.Probability.PMF.EventBind

/-! # One-round inversion bound after arbitrary salt preprocessing has been exposed
For a fixed cache, each password/salt pair is sampled independently of the cache.
The plan can depend on the fresh challenge digest and salt. The argument charges
cached entries only in the sampled salt row, including cached challenge inputs;
an adaptive plan pays once for each query, including its final verification. -/
namespace Foundations.SaltedTrace
open Cslib.Probability.PMF
variable {D S Y : Type} [DecidableEq D] [DecidableEq S] [DecidableEq Y]
  [Fintype D] [Fintype S] [Fintype Y] [Nonempty D] [Nonempty S] [Nonempty Y]

def Win (next : Y → S → Plan D S Y) (c : Cache D S Y) (s : S) (bs : List Y) (y : Y) (x : D) : Prop :=
  let t := (c.lookup (x,s)).getD y
  ∃ w, ((w,s),t) ∈ trace (next t s) (((x,s),t)::c) [] bs

private theorem good (next : Y → S → Plan D S Y) (c : Cache D S Y) (s : S) (bs : List Y) (y : Y)
    (hy : y ∉ (row c s).map Prod.snd ++ bs) (x : D) (win : Win next c s bs y x) :
    x ∈ ((row c s).map (fun e => e.1.1)) ++
      ((trace (next y s) c [] bs).map (fun e => e.1.1)) := by
  cases look : c.lookup (x,s) with
  | some t =>
    apply List.mem_append.mpr; left
    exact List.mem_map.mpr ⟨((x,s),t),List.mem_filter.mpr ⟨lookup_entry c _ _ look,by simp⟩,rfl⟩
  | none =>
    simp only [Win,look,Option.getD_none] at win
    rcases witnesses (next y s) c x s y bs win with h | h | h
    · exact List.mem_append.mpr (Or.inr h)
    · exact (hy (List.mem_append.mpr (Or.inl h))).elim
    · exact (hy (List.mem_append.mpr (Or.inr h))).elim

private theorem uniform_list {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (l : List A) (E : Set A) (sub : ∀ a ∈ E, a∈l) :
    ((uniformOfFintype A).toOuterMeasure E).toReal ≤ l.length/(Fintype.card A : ℝ) := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  gcongr
  have h : (Finset.univ.filter (·∈E)) ⊆ l.toFinset := by
    intro a ha; exact List.mem_toFinset.mpr (sub a (Finset.mem_filter.mp ha).2)
  exact (Finset.card_le_card h).trans l.toFinset_card_le

noncomputable def fixedTrial (next : Y → S → Plan D S Y) (c : Cache D S Y) (s : S) (bs : List Y) :=
  open scoped Classical in
  (uniformOfFintype Y).bind fun y => (uniformOfFintype D).map fun x => decide (Win next c s bs y x)

theorem row_bound (next : Y → S → Plan D S Y) (c : Cache D S Y) (s : S) (bs : List Y) :
    ((fixedTrial next c s bs) true).toReal ≤
      (((row c s).length+bs.length : ℕ):ℝ) * ((Fintype.card D:ℝ)⁻¹+(Fintype.card Y:ℝ)⁻¹) := by
  classical
  let pre := {y : Y | y ∉ (row c s).map Prod.snd ++ bs}
  let K := fun y : Y => (uniformOfFintype D).map fun x => decide (Win next c s bs y x)
  let count := (row c s).length+bs.length
  have bad := uniform_list ((row c s).map Prod.snd ++ bs) preᶜ (by
    intro y hy; exact Classical.not_not.mp hy)
  have bound := toOuterMeasure_bind_failure_toReal_le (uniformOfFintype Y) K pre {true}
    (error:=(count:ℝ)/Fintype.card D) (by positivity) (by
      intro y _ hy
      dsimp [K]; rw [PMF.toOuterMeasure_map_apply]
      have h := uniform_list ((row c s).map (fun e => e.1.1) ++ (trace (next y s) c [] bs).map (fun e => e.1.1))
        ((fun x => decide (Win next c s bs y x)) ⁻¹' {true}) (by
          intro x hx
          exact good next c s bs y hy x (of_decide_eq_true hx))
      simpa [count,length_trace] using h)
  rw [PMF.toOuterMeasure_apply_singleton] at bound
  change ((uniformOfFintype Y).bind K true).toReal ≤ _
  apply bound.trans
  simp only [List.length_append,List.length_map] at bad
  dsimp [count]
  rw [mul_add,← div_eq_mul_inv,← div_eq_mul_inv,add_comm]
  gcongr

theorem row_sum (c : Cache D S Y) : ∑ s : S, (row c s).length = c.length := by
  induction c with
  | nil => simp [row]
  | cons e es ih =>
    have each (s : S) : (row (e::es) s).length = (if e.1.2=s then 1 else 0)+(row es s).length := by
      by_cases eq : e.1.2=s <;> simp [row,eq,Nat.add_comm]
    simpa [each,Finset.sum_add_distrib,ih,Nat.add_comm]

noncomputable def trial (next : Y → S → Plan D S Y) (c : Cache D S Y) (bs : List Y) :=
  (uniformOfFintype S).bind fun s => fixedTrial next c s bs

theorem trial_bound (next : Y → S → Plan D S Y) (c : Cache D S Y) (bs : List Y) :
    (trial next c bs true).toReal ≤
      ((c.length:ℝ)/Fintype.card S+bs.length)*((Fintype.card D:ℝ)⁻¹+(Fintype.card Y:ℝ)⁻¹) := by
  rw [trial,bind_apply_toReal]
  apply (Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (row_bound next c s bs) ENNReal.toReal_nonneg)).trans
  simp only [uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,Nat.cast_add]
  rw [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib]
  have sum : ∑ s : S, ((row c s).length:ℝ) = c.length := by exact_mod_cast row_sum c
  rw [sum]
  have pos : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_of_eq; field_simp

end Foundations.SaltedTrace
