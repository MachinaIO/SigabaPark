import Definitions.Def_Foundations_BernoulliSamples

open Foundations SigabaNeo Cslib.Probability.PMF BernoulliSamples

theorem Foundations.BernoulliSamples.machine_gap (n : ℕ) (p ε : ℝ) (hε : 0 < ε) (he : ε ≤ 3/10)
    (hp : 0 < p) (hn : 4 ≤ n*p*ε^2)
    (X Y : Fin n → PMF Bool) (hX : ∀ i, (X i true).toReal = p)
    (hY : ∀ i, (Y i true).toReal = (1+2*ε)*p) :
    let t := (1+ε)*(n*p)
    let A := test n ⌊t⌋₊
    let q := 4*n+⌊t⌋₊+7
    let states := 109*n+60*⌊t⌋₊+293
    1/2 < A.acceptProb ((pi X).map List.ofFn) - A.acceptProb ((pi Y).map List.ofFn) ∧
    A.cost ≤ 2*n+2 + q*(2*(n+q)+5) + (2*(n+q)+2) +
      6*states*3^3*3^0*Machine.entryBits 3 states 0 := by
  sorry
