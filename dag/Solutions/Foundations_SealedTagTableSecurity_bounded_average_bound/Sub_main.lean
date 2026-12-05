import Definitions.Def_Foundations_SealedTagTableSecurity

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature SealedTagTrials SealedTagTableTrials SealedTagPosterior SealedTagOpeningGame
open Foundations.SealedTagTableSecurity

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ k∈(uniformWord p.keyLen).support, ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (quota : ∀ M : Machine 1, WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true)))
    (A : Machine 1) (w : W) :
    (average p I v n t A w (uniformOfFintype (F v n)) true).toReal ≤
      (A.time.choose 2:ℝ)/2^v +
      (∑ j ∈ Finset.range A.time, (risk p I v n t j A w true).toReal) +
      (SealedTagFreshMachine.budget p n t:ℝ)/2^p.secBits := by
  exact SealedTagTableSecurity.average_bound p I v n t fits width quota A w
