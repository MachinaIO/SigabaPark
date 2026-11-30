import Definitions.Def_Foundations_TESLAStream

open Foundations Foundations.TESLAStream Cslib TESLATimed
variable {K M T State : Type}

theorem solution (f : K → K) (sign : K → M → ProbComp T) (verify : K → M → T → Bool)
    (A : Station K M T State) (auth : ∀ j s k, (A.disclose j s k).eval.map Prod.fst = PMF.pure k)
    (seed : PMF K) (n index : ℕ) :
    ((seed.map (f^[index])).bind fun k => (history f sign verify A n k).eval.map Prod.snd) true ≤
      macTotal f sign verify A seed n index := by
  exact Foundations.TESLAStream.genuine f sign verify A auth seed n index
