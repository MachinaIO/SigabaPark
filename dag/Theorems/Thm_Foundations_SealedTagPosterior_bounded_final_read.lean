import Definitions.Def_Foundations_SealedTagPosterior

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials SealedTagTableTrials
open Foundations.SealedTagPosterior

theorem Foundations.SealedTagPosterior.bounded_final_read (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) (A : Machine 1) (w : W)
    (iv : W × List Full → BitString v) (test : W × List Full → BitString n → PMF Bool) :
    (uniformOfFintype (F v n)).bind (fun f =>
      (A.runWith (fixed p I km f) w []).bind (fun z => test z (f (iv z)))) =
    (A.runWith (lazyOracle p I km v n) w []).bind (fun z => (atIV z.2 (iv z)).bind (test z)) := by
  sorry
