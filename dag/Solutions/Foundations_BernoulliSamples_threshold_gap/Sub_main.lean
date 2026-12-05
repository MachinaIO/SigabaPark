import Definitions.Def_Foundations_BernoulliSamples

open Foundations SigabaNeo Cslib.Probability.PMF BernoulliSamples

theorem solution (n : ℕ) (p ε : ℝ) (hε : 0 < ε) (he : ε ≤ 3/10)
    (hp : 0 < p) (hn : 4 ≤ n*p*ε^2)
    (X Y : Fin n → PMF Bool) (hX : ∀ i, (X i true).toReal = p)
    (hY : ∀ i, (Y i true).toReal = (1+2*ε)*p) :
    let accepts := fun w : Fin n → Bool => (∑ i, (if w i then 1 else 0 : ℝ)) ≤ (1+ε)*(n*p)
    1/2 < prob (pi X) accepts - prob (pi Y) accepts := by
  exact gap_law n p ε hε he hp hn X Y hX hY
