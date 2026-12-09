import Definitions.Def_Foundations_FourSymbolTests

open Foundations FourSymbolState FourSymbolTests Cslib.Probability.PMF

theorem Foundations.FourSymbolState.two_symbol_machine  :
    let A := machine 0 [false,false,false,false] 4
    let real := (uniformOfFintype (Table × Fin 4)).map (encode ∘ (fun x : Table × Fin 4 => observation x.1 2 x.2))
    let ideal := (uniformOfFintype (Fin 4 × Fin 4)).map encode
    A.cost ≤ NextBitForward.adapterBudget 3 4 7 ∧
      A.acceptProb real = 4/96 ∧ A.acceptProb ideal = 1/16 ∧ A.acceptProb real < (1/4^2)*(1+1/4) := by
  sorry
