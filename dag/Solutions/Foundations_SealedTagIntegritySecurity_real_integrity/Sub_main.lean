import Definitions.Def_Foundations_SealedTagIntegritySecurity

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature
open SealedTagCounterRows (wide)
open SealedTagTableSecurity (average)
open Foundations.SealedTagIntegritySecurity

theorem solution (s b v d L m t : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (hl : L≤2^d)
    (fits : ∀ z,MAC.IsMsg p z → z.length+t≤L*m)
    (width : ∀ k∈(uniformWord p.keyLen).support,∀ z,MAC.IsMsg p z → ∀ tag∈(MAC.sign p I k z).support,tag.length=t)
    (quota : ∀ M : Machine 1,WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true))) (A : Machine 1) (x : W) :
    (average p I v (L*m) t A x ((SealedTagSwitch.keyed s b (v+d) m J).map (wide v d L m hl)) true).toReal≤
      Real.sqrt ((maxCost p I v d L m t hl A x:ℝ)/2^s)+(A.time.choose 2:ℝ)/2^v+
        (∑ j∈Finset.range A.time,(SealedTagTrialBound.budget p I v (L*m) t j A x:ℝ)/2^p.secBits)+
        (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  exact SealedTagIntegritySecurity.integrity s b v d L m t J hf secure p I hl fits width quota A x
