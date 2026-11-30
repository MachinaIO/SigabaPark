import Definitions.Def_Foundations_HashIndexedXor

open Foundations Foundations.HashIndexedXor Foundations.EncodedPRF SigabaNeo Cslib

theorem Foundations.HashIndexedXor.query_bound {X : Type} [Fintype X] [DecidableEq X] (L n : ℕ)
    (u v : Fin L → Option X) (hne : u ≠ v)
    (F : PMF (Fin L × X → Fin n → ZMod 2)) :
    let a := test (Y := Fin n → ZMod 2) u v
    let R := experiment (PMF.pure a) F
    let U := experiment (PMF.pure a) (Probability.PMF.uniformOfFintype (Fin L × X → Fin n → ZMod 2))
    (∀ g, (transcript g a).2.length ≤ 2*L) ∧ prob U (·=true) = 1/(2:ℝ)^n ∧
      prob R (·=true) ≤ |prob R (·=true) - prob U (·=true)| + 1/(2:ℝ)^n := by
  sorry
