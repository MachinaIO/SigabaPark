import Definitions.Def_Foundations_MaskedLastPrefix

open Foundations
open SigabaNeo Cslib
open Foundations.MaskedLastPrefix

theorem solution {X : Type} [Fintype X] [AddCommGroup X] (u v : Message X) (ne : u≠v) :
    prob (Probability.PMF.uniformOfFintype X) (fun k => related (encode k u) (encode k v))
      ≤ 1/(Fintype.card X : ℝ) := by
  exact Foundations.MaskedLastPrefix.risk u v ne
