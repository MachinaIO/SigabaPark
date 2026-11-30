import Definitions.Def_Foundations_HashIndexedXor

open Foundations Foundations.HashIndexedXor Foundations.EncodedPRF SigabaNeo Cslib

theorem solution {X : Type} [Fintype X] [DecidableEq X] (L n : ℕ)
    (u v : Fin L → Option X) (hne : u ≠ v)
    (F : PMF (Fin L × X → Fin n → ZMod 2)) :
    let a := test (Y := Fin n → ZMod 2) u v
    let R := experiment (PMF.pure a) F
    let U := experiment (PMF.pure a) (Probability.PMF.uniformOfFintype (Fin L × X → Fin n → ZMod 2))
    (∀ g, (transcript g a).2.length ≤ 2*L) ∧ prob U (·=true) = 1/(2:ℝ)^n ∧
      prob R (·=true) ≤ |prob R (·=true) - prob U (·=true)| + 1/(2:ℝ)^n := by
  dsimp only
  have hi := ideal_probability (Y := Fin n → ZMod 2) u v hne
  have law : prob (experiment (PMF.pure (test u v))
      (Probability.PMF.uniformOfFintype (Fin L × X → Fin n → ZMod 2))) (·=true) = 1/(2:ℝ)^n := by
    simp only [experiment,PMF.pure_map,test_law]
    change prob ((Probability.PMF.uniformOfFintype (Fin L × X → Fin n → ZMod 2)).bind (PMF.pure ∘ _)) _ = _
    rw [PMF.bind_pure_comp]
    unfold prob at hi ⊢
    rw [PMF.toOuterMeasure_map_apply]
    simpa [Set.preimage,Fintype.card_fun,ZMod.card] using hi
  refine ⟨?_,law,?_⟩
  · intro g; rw [test_law]
    simp only [List.length_append,Finset.length_toList]
    have := position_count u
    have := position_count v
    omega
  · rw [law]
    linarith [le_abs_self (prob (experiment (PMF.pure (test u v)) F) (·=true) - 1/(2:ℝ)^n)]
