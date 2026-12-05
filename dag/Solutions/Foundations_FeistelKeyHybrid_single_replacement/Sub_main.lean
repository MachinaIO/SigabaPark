import Definitions.Def_Foundations_FeistelKeyHybrid

open Foundations SigabaNeo Cslib Foundations.FeistelThreeGame Foundations.FeistelKeyHybrid Cslib.Probability.PMF

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (j : Fin 3) (A : Machine 1) :
    let p := params s k n
    let K := uniformOfFintype (Keys k)
    let fixed := (uniformOfFintype (BitString k)).map (round s k n I)
    ∃ a : Keys k, let B := D u s k n I j a A
      B.cost≤FeistelFixedHybrid.factor u k n (sources s k n I a) j A*A.cost ∧
      |prob (K.bind fun keys => stage u s k n I j keys A fixed) (·=true)-
        prob (K.bind fun keys => stage u s k n I j keys A (uniformOfFintype (Table n))) (·=true)|≤
      |outputsOne (PRF.prfExp p (PRF.realFun p I) B)-outputsOne (PRF.prfExp p (PRF.idealFun p) B)| := by
  exact FeistelKeyHybrid.gap u s k n I hn hf j A
