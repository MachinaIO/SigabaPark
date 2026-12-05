import Definitions.Def_Foundations_RSARevealSampling
import CslibFrontier.Probability.Product

/-! # Timeout of the complete bounded RSA blinding table

Each mask position draws independently, using the public unit challenge for
a marked position and the identity multiplier for an ordinary position.
Every finite reveal transcript can use the same table. Aborting the whole
simulation on any failed position costs at most the number of slots times
the single-position timeout. -/
namespace Foundations.RSARevealTableClock
open Cslib.Probability.PMF RSATDF RSARevealSampling RSARevealRange
open scoped ENNReal
variable {I : Type} [Fintype I] {n : ℕ} [NeZero n]

noncomputable def draw (e b T : ℕ) (hb : b<n) (u : (ZMod n)ˣ) :=
  tryLoop (uniformOfFintype (ZMod n)) (eligible e u (interval b hb)) T

noncomputable def table (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (mask : I → Bool) :=
  pi (fun i : I => draw e b T hb (if mask i then y else 1))

theorem timeout (e b T : ℕ) (hb : b<n) (hq : n≤4*b) (y : (ZMod n)ˣ) (mask : I → Bool)
    (permutes : Function.Bijective (fun x : ZMod n => x^e)) :
    (table e b T hb y mask).toOuterMeasure {out | ∃ i : I, out i = none} ≤
      Fintype.card I * ENNReal.ofReal ((3/4 : ℝ)^T) := by
  classical
  let μ := table e b T hb y mask
  let bad := fun (i : I) => {out : I → Option (ZMod n) | out i = none}
  have hs : {out : I → Option (ZMod n) | ∃ i, out i = none} = ⋃ i, bad i := by ext; simp [bad]
  rw [hs]
  apply (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure bad).trans
  calc
    _ ≤ ∑ _i : I, ENNReal.ofReal ((3/4 : ℝ)^T) := by
      apply Finset.sum_le_sum
      intro i _
      let u : (ZMod n)ˣ := if mask i then y else 1
      have h := clock e b T u (u.mulRight.bijective.comp permutes) hb hq
      have hmap : μ.map (fun x => x i) = draw e b T hb u := pi_map_eval _ i
      have hm := congrArg (fun p : PMF (Option (ZMod n)) => p none) hmap
      rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply] at hm
      change μ.toOuterMeasure ((fun x => x i) ⁻¹' {none}) ≤ _
      rw [hm]
      exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)
    _ = _ := by simp [nsmul_eq_mul]

end Foundations.RSARevealTableClock
