import Definitions.Def_Foundations_SealedTagTrialBound

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature
open SealedTagTableSecurity (risk average)
open Foundations.SealedTagTrialBound

theorem solution (s k : ℕ) (J : Impl PRF.sig) (p : MAC.Params) (I : Impl MAC.sig) (v d L m t : ℕ) (hl : L≤2^d)
    (fits : ∀ msg,MAC.IsMsg p msg → msg.length+t≤L*m)
    (width : ∀ key∈(uniformWord p.keyLen).support,∀ msg, MAC.IsMsg p msg → ∀ tag∈(MAC.sign p I key msg).support,tag.length=t)
    (quota : ∀ M : Machine 1,WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true))) (A : Machine 1) (w : W) :
    let D := SealedTagSwitch.keyed s k (v+d) m J
    let a := SealedTagBlockReduction.observer p I v d L m t hl A w
    (average p I v (L*m) t A w (D.map (SealedTagCounterRows.wide v d L m hl)) true).toReal≤
      |SealedTagSwitch.observes D a-SealedTagSwitch.observes (uniformOfFintype (PRF.Funs (v+d) m)) a|+
        (A.time.choose 2:ℝ)/2^v+(∑ j∈Finset.range A.time,(budget p I v (L*m) t j A w:ℝ)/2^p.secBits)+
        (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  exact SealedTagTrialBound.integrity s k J p I v d L m t hl fits width quota A w
