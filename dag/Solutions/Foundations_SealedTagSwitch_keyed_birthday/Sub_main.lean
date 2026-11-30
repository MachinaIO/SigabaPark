import Definitions.Def_Foundations_SealedTagSwitch

open Foundations
open Cslib SigabaNeo Probability.PMF RandomNonceCollision SealedTagHybrid SealedTagBirthday SealedTagPRF
open Foundations.SealedTagSwitch

theorem solution (s keyBits v k : ℕ) (I : Impl PRF.sig) (p : MAC.Params) (M : Impl MAC.sig)
    (km : W) (t j : ℕ) (A : Machine 1) (w : W) (iv : View → BitString v)
    (test : View → BitString k → ProbComp Bool) :
    let r := localSign p M km v k t j
    let a := terminal r A w iv test
    let D := keyed s keyBits v k I
    a.IsQueryBounded (A.time+1) ∧
    |((D.bind (play r A w iv test)) true).toReal - (ideal r A w iv test true).toReal| ≤
      |observes D a - observes (uniformOfFintype (PRF.Funs v k)) a| + (A.time.choose 2 : ℝ)/2^v := by
  exact SealedTagSwitch.comparison s keyBits v k I p M km t j A w iv test
