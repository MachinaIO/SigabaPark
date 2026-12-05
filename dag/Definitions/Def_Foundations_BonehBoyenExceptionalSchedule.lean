import Definitions.Def_Foundations_BonehBoyenRootSchedule
import Definitions.Def_Foundations_BonehBoyenHeaderHybrid

/-! # Exceptional roots and public polynomial commitments for BB
The schedule polynomial is built by multiplying the linear factors X+u,
so division by any scheduled factor is public. The probability that its
value at an independent challenge exponent vanishes counts distinct roots,
including schedules with repeated slots.
-/
namespace Foundations.BonehBoyen.ExceptionalSchedule
open Cslib
open scoped ENNReal
variable {F : Type} [Field F] [DecidableEq F]

def value (tags : List F) (x : F) := (tags.map (fun u => x+u)).prod

def mulLinear (u : F) (cs : List F) : List F :=
  match cs with
  | [] => []
  | v::vs => u*v :: List.zipWith (·+·) (v::vs) ((vs.map (u*·))++[0])

private theorem plus_eval (x : F) (cs ds : List F) (len : cs.length=ds.length) :
    evalPoly x (List.zipWith (·+·) cs ds)=evalPoly x cs+evalPoly x ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [evalPoly]
  | cons c cs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zipWith_cons_cons,evalPoly,ih ds len];ring

private theorem shifted (u x : F) (cs : List F) :
    evalPoly x ((cs.map (u*·))++[0])=u*evalPoly x cs := by
  induction cs with
  | nil => simp [evalPoly]
  | cons c cs ih => simp only [List.map_cons,List.cons_append,evalPoly,ih];ring

theorem linear_law (u x : F) (cs : List F) :
    evalPoly x (mulLinear u cs)=(x+u)*evalPoly x cs := by
  cases cs with
  | nil => simp [mulLinear,evalPoly]
  | cons c cs =>
    simp only [mulLinear,evalPoly]
    rw [plus_eval x (c::cs) ((cs.map (u*·))++[0]) (by simp),shifted,evalPoly]
    ring

def coefficients : List F → List F
  | [] => [1]
  | u::us => mulLinear u (coefficients us)

theorem eval_roots (us : List F) (x : F) : evalPoly x (coefficients us)=value us x := by
  induction us with
  | nil => simp [coefficients,evalPoly,value]
  | cons u us ih => simp [coefficients,linear_law,ih,value]

theorem zero_iff (us : List F) (a : F) : value us a=0 ↔ -a∈us := by
  induction us with
  | nil => simp [value]
  | cons u us ih =>
    simp only [value,List.map_cons,List.prod_cons,mul_eq_zero,List.mem_cons] at ih ⊢
    rw [ih]
    constructor <;> rintro (h|h)
    · left;linear_combination -h
    · exact Or.inr h
    · left;linear_combination -h
    · exact Or.inr h

theorem exceptional [Fintype F] (us : List F) :
    (Probability.PMF.uniformOfFintype F).toOuterMeasure {a | evalPoly a (coefficients us)=0}
      ≤ us.length * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let D := Probability.PMF.uniformOfFintype F
  let E (i : Fin us.length) : Set F := {-us[i]}
  have sub : {a : F | evalPoly a (coefficients us)=0} ⊆ ⋃ i,E i := by
    intro a ha
    have hm := (zero_iff us a).mp ((eval_roots us a).symm.trans ha)
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,by simp [E,he]⟩
  have law (i : Fin us.length) : D.toOuterMeasure (E i)=(Fintype.card F : ℝ≥0∞)⁻¹ := by
    dsimp only [E,D]
    rw [PMF.toOuterMeasure_apply_singleton,Probability.PMF.uniformOfFintype_apply]
  exact ((D.toOuterMeasure.mono sub).trans (MeasureTheory.measure_iUnion_fintype_le D.toOuterMeasure E)).trans_eq
    (by simp [law])
end Foundations.BonehBoyen.ExceptionalSchedule
