import Definitions.Def_Foundations_Compose
import Definitions.Def_Foundations_ROM

/-! # Sequential native machines acting on correlated random records
The same sampled record is threaded through a deterministic routing stage
and terminal computation. Both local laws are needed only on its support. -/
namespace Foundations.ChapterThirteenNativeSequence
open SigabaNeo Cslib ROM
theorem run {α : Type} (A B C : Machine) (input : Word) (μ : PMF α) (first mid last : α → Word)
    (sample : A.run input=μ.map first)
    (route : ∀ x∈μ.support,B.run (first x)=PMF.pure (mid x))
    (finish : ∀ x∈μ.support,C.run (mid x)=PMF.pure (last x)) :
    ((A.andThenLin B).andThenLin C).run input=μ.map last := by
  rw [Machine.run_andThenLin,Machine.run_andThenLin,sample,PMF.bind_map,PMF.bind_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  simp only [Function.comp_apply,route x hx,PMF.pure_bind,finish x hx]
end Foundations.ChapterThirteenNativeSequence
