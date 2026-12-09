import Definitions.Def_Foundations_SealedTagHiddenTags

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature
open Foundations.SealedTagHiddenTags

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    (forger p v n t j A w).IsQueryBounded 1 ∧
    (A.runWith (localOracle p I k v n t j false) w []).bind
      (fun z => MAC.forgeryWins p I k (signed z.2) (candidate n t z.1 z.2)) =
      (ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
        (fun z => MAC.forgeryWins p I k z.2 z.1) := by
  exact SealedTagHiddenTags.real_trial p I k v n t j fits width A w
