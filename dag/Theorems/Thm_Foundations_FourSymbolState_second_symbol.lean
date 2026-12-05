import Definitions.Def_Foundations_FourSymbolState

open Foundations FourSymbolState Cslib.Probability.PMF

theorem Foundations.FourSymbolState.second_symbol  :
    let U := uniformOfFintype Table
    prob U (fun s => (observation s 0 0).2 = 0) = 14/24 ∧
      prob U (fun s => (observation s 0 0).2 = 0) ≠ 2/4 := by
  sorry
