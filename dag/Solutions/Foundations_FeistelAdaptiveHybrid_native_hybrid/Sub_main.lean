import Definitions.Def_Foundations_FeistelAdaptiveHybrid

open Foundations SigabaNeo Cslib Foundations.FeistelThreeGame Foundations.FeistelAdaptiveHybrid Cslib.Probability.PMF
open Foundations.FeistelKeyHybrid (Keys Table)

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (A : Machine 1) :
    let p := params s k n
    let K := uniformOfFintype (Keys k)
    let fixed := (uniformOfFintype (BitString k)).map (round s k n I)
    ∃ a : Keys k, let B := D u s k n I a j A
      B.cost≤factor u s k n I a j A*A.cost ∧
      |prob (K.bind fun keys => stage u s k n I j keys A fixed) (·=true)-
        prob (K.bind fun keys => stage u s k n I j keys A (uniformOfFintype (Table n))) (·=true)|≤
      |outputsOne (PRF.prfExp p (PRF.realFun p I) B)-outputsOne (PRF.prfExp p (PRF.idealFun p) B)| := by
  exact FeistelAdaptiveHybrid.gap u s k n I hn hf j A
