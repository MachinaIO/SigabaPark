import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Perm

/-! A four-symbol finite model for checking whether the formulas in
Boneh–Shoup Lemmas 3.8–3.9 are valid at every alphabet size. The sample space
contains all 24 permutations, with no key scheduling or message data. -/

namespace Foundations.FourSymbolState

abbrev Table := Equiv.Perm (Fin 4)

def observation (s : Table) (i j : Fin 4) : Fin 4 × Fin 4 :=
  let i₁ := i + 1
  let j₁ := j + s i₁
  let s₁ := (Equiv.swap i₁ j₁).trans s
  let i₂ := i₁ + 1
  let j₂ := j₁ + s₁ i₂
  let s₂ := (Equiv.swap i₂ j₂).trans s₁
  (s₁ (s₁ i₁ + s₁ j₁),s₂ (s₂ i₂ + s₂ j₂))

end Foundations.FourSymbolState
