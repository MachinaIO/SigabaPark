import Definitions.Def_Foundations_SealedTagIdealAssembly

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagTrials SealedTagOneSignature
open Foundations.SealedTagIdealAssembly

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    ideal p I k v n t A w true =
      (∑ j ∈ Finset.range A.time, macTrial p I k v n t j A w true) +
        ((A.runWith (publicOracle p v t) w []).bind fun z => fresh p I k v n t z.1 z.2) true := by
  exact SealedTagIdealAssembly.independent p I k v n t fits width A w
