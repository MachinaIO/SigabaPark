import Definitions.Def_Foundations_BonehBoyenRandomTarget
import CslibFrontier.Probability.StatisticalDistance.Coupling

/-! # Selective IBE's two public KDF coordinates
The public header has exponents (ρ,κρ). A uniform pair of field elements
has a different law on ρ=0. The coupling retains the setup shift κ and
bounds the error by 1/q. Recovering κ from the input exponents in this
distributional reparametrization does not supply its value on group tapes.
-/
namespace Foundations.BonehBoyen.HeaderHybrid
open SigabaNeo Cslib
open scoped ENNReal
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
noncomputable abbrev U := Probability.PMF.uniformOfFintype F
abbrev Sample := F × F × F

private theorem constMap {α β : Type} (D : PMF α) (b : β) : D.map (fun _ => b)=PMF.pure b := PMF.map_const ..
noncomputable def coins : PMF (Sample F) := (U F).bind fun ρ => (U F).bind fun κ => (U F).map fun y => (ρ,κ,y)
def left (s : Sample F) : Sample F := (s.1,s.2.1,s.2.1*s.1)
def right (s : Sample F) : Sample F := (s.1,s.2.1,if s.1=0 then s.2.2 else s.2.1*s.1)
noncomputable def independent : PMF (Sample F) := (U F).bind fun ρ => (U F).bind fun y =>
  if ρ=0 then (U F).map fun κ => (ρ,κ,y) else PMF.pure (ρ,y/ρ,y)

theorem ticket : (coins F).map (right F)=independent F := by
  simp only [coins,independent,PMF.map_bind]
  congr 1;funext ρ
  by_cases h : ρ=0
  · simp only [h,ite_true,PMF.map_comp,Function.comp_def,right]
    simp only [ite_true,PMF.map]
    exact PMF.bind_comm _ _ _
  · simp only [h,ite_false,PMF.map_comp,Function.comp_def,right,PMF.map_const]
    let e := Equiv.mulRight₀ ρ h
    have un := Probability.PMF.uniformOfFintype_map_equiv e
    conv_rhs => unfold U; rw [←un,PMF.bind_map]
    simp only [PMF.bind_pure_comp,Function.comp_def,e,Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ h]
    simp only [constMap]

theorem coupled : Probability.PMF.CoupledWithin ((coins F).map (left F)) (independent F)
    (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine ⟨(coins F).map (fun s => (left F s,right F s)),?_,?_,?_⟩
  · rw [PMF.map_comp];rfl
  · rw [PMF.map_comp,←ticket];rfl
  rw [PMF.toOuterMeasure_map_apply]
  have inc : (fun s => (left F s,right F s)) ⁻¹' {p | p.1≠p.2} ⊆
      (Prod.fst : Sample F → F) ⁻¹' {0} := by
    intro s h
    by_contra bad
    exact h (by simp [left,right,show s.1≠0 from bad])
  apply (MeasureTheory.OuterMeasure.mono _ inc).trans_eq
  change (coins F).toOuterMeasure (Prod.fst ⁻¹' ({0} : Set F)) = _
  rw [←PMF.toOuterMeasure_map_apply]
  have fst : (coins F).map Prod.fst=U F := by
    simp [coins,PMF.map_bind,PMF.map_comp,Function.comp_def,constMap]
  rw [fst,PMF.toOuterMeasure_apply_singleton,Probability.PMF.uniformOfFintype_apply]

theorem header : (independent F).map (fun s => (s.1,s.2.2)) =
    Probability.PMF.uniformOfFintype (F × F) := by
  have pair := Probability.PMF.uniformOfFintype_bind_map (fun x y : F => (x,y))
  have eq : (U F).bind (fun x => (U F).map (fun y => (x,y))) = _ := pair.trans (PMF.map_id _)
  rw [←eq,independent]
  simp only [PMF.map_bind]
  congr 1;funext ρ
  rw [PMF.map]
  congr 1;funext y
  by_cases h : ρ=0 <;> simp [h,PMF.map_comp,Function.comp_def,constMap]

end Foundations.BonehBoyen.HeaderHybrid
