import Definitions.Def_Foundations_SealedTagTableTrials

open Foundations
open SigabaNeo Cslib Probability.PMF RandomNonceCollision SealedTagOneSignature SealedTagTrials
open Foundations.SealedTagTableTrials

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I km m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    let fresh := ((A.runWith (SealedTagIdealAssembly.publicOracle p v t) w []).bind fun z =>
      SealedTagIdealAssembly.fresh p I km v n t z.1 z.2) true
    ((tableTrial p I km v n t A w) true).toReal ≤ (A.time.choose 2:ℝ)/2^v +
      ((∑ j ∈ Finset.range A.time, macTrial p I km v n t j A w true) + fresh).toReal := by
  exact SealedTagTableTrials.split_bound p I km v n t fits width A w
