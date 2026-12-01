import Definitions.Def_Foundations_ThresholdBLSFraming
import CslibFrontier.Probability.PMF.EventBind

/-! The trusted independent roster and its one-key embedding for the accountable BLS game. -/
namespace Foundations.ThresholdBLSIndependent
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSFraming
open Probability.PMF
variable (P : Certified.Params) {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
variable (code : M ↪ W)
abbrev Rest (v : I) := {i : I // i≠v} → F P
def split (v : I) : (F P × Rest P v) ≃ (I → F P) where
  toFun z i := if h : i=v then z.1 else z.2 ⟨i,h⟩
  invFun f := (f v,fun j => f j)
  left_inv z := by
    obtain ⟨a,f⟩ := z
    apply Prod.ext
    · simp
    · funext j;simp [j.property]
  right_inv f := by funext j;by_cases e : j=v <;> simp [e]

theorem draw (v : I) {Y : Type} (test : (I → F P) → PMF Y) :
    (uniformOfFintype (F P)).bind (fun a => (uniformOfFintype (Rest P v)).bind (fun r => test (split P v (a,r)))) =
      (uniformOfFintype (I → F P)).bind test := by
  have he := uniformOfFintype_map_equiv (split P v)
  conv_rhs => rw [←he,PMF.bind_map,←uniformOfFintype_prod,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]

abbrev Client (I M : Type) (P : Certified.Params) := (I → W) → (I → F P) → ProbOracleComp Spec (Output I M)

noncomputable def adversary (v : I) (A : Client I M P) (pk : W) : ProbOracleComp Spec W := do
  let r ← ProbOracleComp.sample (ProbComp.uniform (Rest P v))
  reduce P code v A (split P v (0,r)) pk

def success (r : Option (M × Finset M)) := ∃ m l,r=some (m,l) ∧ m∉l

open Classical in
noncomputable def frame (v : I) (t Q : ℕ) (A : Client I M P) (a : I → F P) (H : M → F P) :=
  (ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H))
    (A (fun i => P.val.g2 (a i).val) (leak P v a)) []).map (fun o => decide (won P v t a H o))

noncomputable def ordinary (v : I) (Q : ℕ) (A : Client I M P) (a : F P) (H : M → F P) :=
  (ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H))
    (adversary P code v A (P.val.g2 a.val)) []).map (fun z => BLSForgery.finish P code (scalar P a) (scalar P ∘ H) z.1 z.2)

theorem accountable (v : I) (t Q : ℕ) (A : Client I M P) (H : M → F P) :
    prob ((uniformOfFintype (I → F P)).bind (fun a => frame P code v t Q A a H)) (·=true) ≤
    prob ((uniformOfFintype (F P)).bind (fun a => ordinary P code v Q A a H)) success := by
  classical
  rw [←draw P v]
  unfold prob
  rw [toOuterMeasure_bind_toReal,toOuterMeasure_bind_toReal]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  simp only [ordinary,adversary,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    ProbComp.eval_uniform,PMF.bind_map,PMF.map_bind,Function.comp_def]
  rw [toOuterMeasure_bind_toReal,toOuterMeasure_bind_toReal]
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  let full := split P v (a,r)
  let other := split P v (0,r)
  have target : full v=a := by simp [full,split]
  have known (j : I) (off : j≠v) : other j=full j := by simp [other,full,split,off]
  have bound := fresh P code v t full other H Q A known
  simp only [frame,PMF.toOuterMeasure_map_apply]
  unfold prob at bound
  rw [target] at bound
  simp only [Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq,←show full=split P v (a,r) from rfl,target]
  apply bound.trans
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
  apply PMF.toOuterMeasure_mono
  rintro ⟨w,l⟩ ⟨⟨m,hm,fresh⟩,_⟩
  exact ⟨m,l.toFinset,hm,by simpa using fresh⟩

end Foundations.ThresholdBLSIndependent
