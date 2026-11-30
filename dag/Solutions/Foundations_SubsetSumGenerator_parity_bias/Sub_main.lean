import Definitions.Def_Foundations_SubsetSumProjection

open Foundations SigabaNeo Cslib Cslib.Probability.PMF SubsetSumProjection

theorem solution {n q : ℕ} [NeZero q] [Fact q.Prime] (hq : 2*n+1<q) (s r : Fin n → Bool) (D : Instance n q → PMF Bool) :
    (((planted s).bind (fun atg => predict D atg r)) (parity s r)).toReal =
      1/2 + ((((planted s).bind D) true).toReal -
        (((uniformOfFintype (Instance n q)).bind D) true).toReal)/(2*(n+1)) := by
  exact SubsetSumProjection.parity_reduction hq s r D
