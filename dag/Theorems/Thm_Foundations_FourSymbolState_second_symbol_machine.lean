import Definitions.Def_Foundations_FourSymbolTests

open Foundations FourSymbolState FourSymbolTests Cslib.Probability.PMF

theorem Foundations.FourSymbolState.second_symbol_machine  :
    let A := machine 2 [false,false] 4
    let real := (uniformOfFintype Table).map (encode ∘ (fun s : Table => observation s 0 0))
    let ideal := (uniformOfFintype (Fin 4 × Fin 4)).map encode
    A.cost ≤ NextBitForward.adapterBudget 3 4 7 ∧
      A.acceptProb real = 14/24 ∧ A.acceptProb ideal = 1/4 ∧ A.acceptProb real ≠ 2/4 := by
  sorry
