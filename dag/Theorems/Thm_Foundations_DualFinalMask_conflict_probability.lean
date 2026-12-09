import Definitions.Def_Foundations_DualFinalMask

open Foundations
open SigabaNeo Cslib MaskedLastPrefix
open Foundations.DualFinalMask

theorem Foundations.DualFinalMask.conflict_probability {X : Type} [Fintype X] [AddCommGroup X] (u v : Msg X) (ne : u≠v) :
    prob (Probability.PMF.uniformOfFintype (Bool → X)) (fun k => related (enc k u) (enc k v))
      ≤ 1/(Fintype.card X : ℝ) := by
  sorry
