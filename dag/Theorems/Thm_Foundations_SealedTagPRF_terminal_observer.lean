import Definitions.Def_Foundations_SealedTagPRF

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagHybrid SealedTagBirthday
open Foundations.SealedTagPRF

theorem Foundations.SealedTagPRF.terminal_observer {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W)
    (iv : View → BitString v) (test : View → BitString k → ProbComp Bool) :
    (terminal r A w iv test).IsQueryBounded (A.time+1) ∧
    ∀ f, run f (terminal r A w iv test)=play r A w iv test f := by
  sorry
