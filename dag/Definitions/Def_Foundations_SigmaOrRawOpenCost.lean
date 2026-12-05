import Definitions.Def_Foundations_SigmaOrRawFieldPrice

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawOpening
theorem bound : Poly size (fun i => (seq (prep i) (seq (flat i) (last i))).bound) :=
    GQCost.sqStage (z:=size) (a:=prep) (b:=fun i => seq (flat i) (last i)) price
      (GQCost.sqStage (z:=size) (a:=flat) (b:=last) flatPrice endPrice)
theorem uniform : ∃ K d : ℕ,∀ i : Args,(machine i.i i.M).cost≤K*(size i+1)^d := by
  obtain ⟨k,d,law⟩ := bound
  exact ⟨k,d,fun i => (seq (prep i) (seq (flat i) (last i))).cost.trans (law i)⟩
end Foundations.SigmaOrRawOpenCost
