import Definitions.Def_Foundations_Impl_PRPSwitch

open SigabaNeo Foundations

theorem solution (n : ℕ) (A : Machine 1) (w : List Bool) :
    |outputsOne (PRPSwitch.game n (PRPSwitch.permLaw n) A w) -
        outputsOne (PRPSwitch.game n (PRPSwitch.funLaw n) A w)| ≤
      (A.time.choose 2 : ℝ) / 2 ^ n :=
  PRPSwitch.switching n A w
