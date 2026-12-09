import Definitions.Def_Foundations_SigmaOrRawCall

namespace Foundations.SigmaOrRawClockRules
open SigabaNeo Cslib ShamirRoot MerkleBounds
variable {I J : Type} {z : I → ℕ} {sz : J → ℕ}
theorem substitute (f : J → ℕ) (g : I → J) (h : Poly sz f)
    (q : Poly z (fun i => sz (g i))) : Poly z (fun i => f (g i)) := by
  obtain ⟨c,d,h⟩ := h
  exact ((MerkleBounds.const c).mul ((q.add (MerkleBounds.const 1)).pow d)).of_le (fun i => h (g i))
theorem invoke (p : I → Stage) (m : I → Machine) (a : Poly z (fun i => (p i).bound))
    (b : Poly z (fun i => (m i).cost)) : Poly z (fun i => (SigmaOrRawCall.invoke (p i) (m i)).bound) :=
  ((MerkleBounds.const 500000).mul a).mul ((((MerkleBounds.const 4).mul a).add (MerkleBounds.const 15921400)).mul b)
theorem stageCost (a : I → Stage) (h : Poly z (fun i => (a i).bound)) : Poly z (fun i => (a i).M.cost) :=
  h.of_le (fun i => (a i).cost)
theorem chain (a b : I → Machine) (ha : Poly z (fun i => (a i).cost)) (hb : Poly z (fun i => (b i).cost)) :
    Poly z (fun i => ((a i).andThenLin (b i)).cost) :=
  (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul (a i) (b i))
end Foundations.SigmaOrRawClockRules
