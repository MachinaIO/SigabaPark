import Definitions.Def_Foundations_SealedTagTrials

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature
open Foundations.SealedTagTrials

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    ((A.runWith (oracle p I k v n) w []).bind (fun z => repeated p I k n t z.1 z.2)) true =
      ∑ j ∈ Finset.range A.time, macTrial p I k v n t j A w true := by
  exact SealedTagTrials.assembly p I k v n t fits width A w
