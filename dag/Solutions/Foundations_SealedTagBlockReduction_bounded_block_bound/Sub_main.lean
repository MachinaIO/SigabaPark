import Definitions.Def_Foundations_SealedTagBlockReduction

open Foundations
open Cslib SigabaNeo Probability.PMF SealedTagPRF SealedTagTrials SealedTagCounterRows SealedTagTableSecurity SealedTagPosterior SealedTagOneSignature
open Foundations.SealedTagBlockReduction

theorem solution (s keyBits : ℕ) (J : Impl PRF.sig) (p : MAC.Params) (I : Impl MAC.sig)
    (v d L m t : ℕ) (hl : L≤2^d) (fits : ∀ msg, MAC.IsMsg p msg → msg.length+t≤L*m)
    (width : ∀ k∈(uniformWord p.keyLen).support, ∀ msg, MAC.IsMsg p msg → ∀ tag∈(MAC.sign p I k msg).support, tag.length=t)
    (quota : ∀ M : Machine 1, WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true)))
    (A : Machine 1) (w : W) :
    let D := SealedTagSwitch.keyed s keyBits (v+d) m J
    let a := SealedTagBlockReduction.observer p I v d L m t hl A w
    a.IsQueryBounded ((A.time+1)*L) ∧
    (average p I v (L*m) t A w (D.map (wide v d L m hl)) true).toReal ≤
      |SealedTagSwitch.observes D a-SealedTagSwitch.observes (uniformOfFintype (PRF.Funs (v+d) m)) a|+
      (A.time.choose 2:ℝ)/2^v+
      (∑ j ∈ Finset.range A.time, (risk p I v (L*m) t j A w true).toReal)+
      (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  exact SealedTagBlockReduction.block_bound s keyBits J p I v d L m t hl fits width quota A w
