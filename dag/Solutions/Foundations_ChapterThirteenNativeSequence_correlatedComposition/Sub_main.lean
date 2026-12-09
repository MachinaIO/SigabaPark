import Definitions.Def_Foundations_ChapterThirteenNativeSequence

open Foundations ChapterThirteenNativeSequence
open SigabaNeo Cslib ROM

/-- A native three-machine composition preserves each sampled record through its routing and terminal stages on the true sampling support. -/
theorem solution {α : Type} (A B C : Machine) (input : Word) (μ : PMF α) (first mid last : α → Word)
    (sample : A.run input=μ.map first)
    (route : ∀ x∈μ.support,B.run (first x)=PMF.pure (mid x))
    (finish : ∀ x∈μ.support,C.run (mid x)=PMF.pure (last x)) :
    ((A.andThenLin B).andThenLin C).run input=μ.map last := by
  exact ChapterThirteenNativeSequence.run A B C input μ first mid last sample route finish
