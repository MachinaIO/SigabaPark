import Definitions.Def_Foundations_FourSymbolState

open Foundations FourSymbolState Cslib.Probability.PMF

theorem Foundations.FourSymbolState.two_symbols  :
    let U := uniformOfFintype (Table × Fin 4)
    prob U (fun x => observation x.1 2 x.2 = (0,0)) = 4/96 ∧
      prob U (fun x => observation x.1 2 x.2 = (0,0)) < (1/4^2)*(1+1/4) := by
  sorry
