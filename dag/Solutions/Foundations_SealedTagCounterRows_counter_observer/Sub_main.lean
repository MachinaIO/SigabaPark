import Definitions.Def_Foundations_SealedTagCounterRows

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagPRF PRFOutputBlocks
open Foundations.SealedTagCounterRows

theorem solution (v d L m : ℕ) (hl : L≤2^d) (r : Local v (L*m)) (A : Machine 1) (w : List Bool)
    (iv : View → BitString v) (test : View → BitString (L*m) → ProbComp Bool) :
    let a := adapt v d L m hl (terminal r A w iv test)
    a.IsQueryBounded ((A.time+1)*L) ∧
    (∀ f, run f a = play r A w iv test (wide v d L m hl f)) ∧
    (uniformOfFintype (PRF.Funs (v+d) m)).bind (fun f => run f a) =
      (uniformOfFintype (PRF.Funs v (L*m))).bind (play r A w iv test) := by
  exact SealedTagCounterRows.observer v d L m hl r A w iv test
