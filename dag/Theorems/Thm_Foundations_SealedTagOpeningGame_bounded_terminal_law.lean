import Definitions.Def_Foundations_SealedTagOpeningGame

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials SealedTagPosterior SealedTagTableTrials
open Foundations.SealedTagOpeningGame

theorem Foundations.SealedTagOpeningGame.bounded_terminal_law (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (w : W) (s : List Full) (good : Well v n s) :
    (atIV s (chooseIV v (w,s))).bind (check p I k v n t (w,s)) =
      terminal p I k v n t (w,s) := by
  sorry
