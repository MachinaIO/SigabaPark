import Definitions.Def_Foundations_SigmaOrRawAnswerCost
import Definitions.Def_Foundations_SigmaActiveFiveInstall

namespace Foundations.SigmaOrRawInstall
open SigabaNeo Cslib MerkleBounds ShamirRoot SigmaActiveFive
open SigmaOrRawClockRules
structure Config where
  start : SigmaOrRawOpenCost.Args
  answer : SigmaOrRawOpenCost.Args
  N : ℕ
  L : ℕ
  A : Machine 5
noncomputable def parts (i : Config) : Parts :=
  ⟨SigmaOrRawOpening.machine i.start.i i.start.M,(SigmaOrRawAnswer.stage i.answer.i i.answer.M).M⟩
noncomputable def compiled (i : Config) := machine (parts i) i.N i.L i.A (false,[])
def size (i : Config) := SigmaOrRawOpenCost.size i.start+SigmaOrRawOpenCost.size i.answer+i.N+i.L+i.A.cost
theorem uniform : ∃ K d : ℕ,∀ i : Config,(compiled i).cost≤K*(size i+1)^d := by
  have s : Poly size (fun i => SigmaOrRawOpenCost.size i.start) := linear (by intro i;unfold size;omega)
  have r : Poly size (fun i => SigmaOrRawOpenCost.size i.answer) := linear (by intro i;unfold size;omega)
  have n : Poly size Config.N := linear (by intro i;unfold size;omega)
  have l : Poly size Config.L := linear (by intro i;unfold size;omega)
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have hs := substitute (fun j : SigmaOrRawOpenCost.Args => (SigmaOrRawOpening.machine j.i j.M).cost) Config.start SigmaOrRawOpenCost.uniform s
  have hr := substitute (fun j : SigmaOrRawOpenCost.Args => (SigmaOrRawAnswer.stage j.i j.M).M.cost) Config.answer SigmaOrRawAnswerCost.uniform r
  obtain ⟨C,e,h⟩ := SigmaActiveFiveCost.uniform
  exact ((MerkleBounds.const C).mul ((((((hs.add hr).add n).add l).add a).add (MerkleBounds.const 1)).pow e)).of_le
    (fun i => h (parts i) i.N i.L i.A false)
end Foundations.SigmaOrRawInstall
