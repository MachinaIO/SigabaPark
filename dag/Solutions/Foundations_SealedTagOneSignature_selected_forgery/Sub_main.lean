import Definitions.Def_Foundations_SealedTagOneSignature

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagExtraction
open Foundations.SealedTagOneSignature

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : SealedTagOneSignature.W) (v n t j : ℕ) (A : Machine 1) (w : SealedTagOneSignature.W) :
    (forger p v n t j A w).IsQueryBounded 1 ∧
    ((ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
      (fun z => MAC.forgeryWins p I k z.2 z.1)) =
    (A.runWith (localOracle p I k v n t j true) w []).bind
      (fun z => MAC.forgeryWins p I k (signed z.2) (candidate n t z.1 z.2)) := by
  exact SealedTagOneSignature.experiment p I k v n t j A w
