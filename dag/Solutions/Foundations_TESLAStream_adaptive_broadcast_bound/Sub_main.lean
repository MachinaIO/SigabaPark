import Definitions.Def_Foundations_TESLAStream

open Foundations Foundations.TESLAStream Cslib TESLA TESLATimed
variable {K M T State : Type}

theorem solution (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (seed : PMF K) (n index : ℕ) :
    ((seed.map (f^[index])).bind fun k => (history f sign verify A n k).eval.map Prod.snd) true ≤
      total f sign verify A seed n index := by
  exact Foundations.TESLAStream.stream f sign verify A seed n index
