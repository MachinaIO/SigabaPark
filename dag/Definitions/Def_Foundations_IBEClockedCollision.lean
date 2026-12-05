import Definitions.Def_Foundations_IBEClockedTape
import CslibFrontier.Probability.UniformEmbedding
/-! # Birthday loss of the exact physical IBE random-oracle tape -/
namespace Foundations.IBEClockedCollision
open SigabaNeo Cslib
abbrev Bits (n : ℕ) := Fin n → Bool
def tape (t n : ℕ) := fun v : Fin t → Bits n => List.ofFn (fun i => List.ofFn (v i))
theorem tape_law (t n : ℕ) :
    (Probability.PMF.iid (uniformWord n) t).map List.ofFn =
      (Probability.PMF.uniformOfFintype (Fin t → Bits n)).map (tape t n) := by
  change (Probability.PMF.iid ((Probability.PMF.uniformOfFintype (Bits n)).map List.ofFn) t).map List.ofFn=_
  rw [Probability.PMF.iid_map,Probability.PMF.iid_uniformOfFintype,PMF.map_comp]
  rfl
theorem collision (t n : ℕ) :
    (((Probability.PMF.iid (uniformWord n) t).map List.ofFn).toOuterMeasure
      {v : List (List Bool) | ¬v.Nodup}).toReal ≤ ((t*(t-1) : ℕ) : ℝ)/(2*2^n) := by
  rw [tape_law,PMF.toOuterMeasure_map_apply]
  have pre : (tape t n) ⁻¹' {v | ¬v.Nodup} = {f | ¬Function.Injective f} := by
    ext f
    simp only [Set.mem_preimage,Set.mem_setOf_eq,tape,List.nodup_ofFn]
    constructor
    · exact fun h hi => h (List.ofFn_injective.comp hi)
    · exact fun h hi => h (fun _ _ eq => hi (congrArg List.ofFn eq))
  rw [pre]
  simpa [Bits,Fintype.card_fun] using Probability.prob_not_injective_uniform_le (Fin t) (Bits n)
end Foundations.IBEClockedCollision
