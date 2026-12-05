import Definitions.Def_Foundations_CMACPrefixPair

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib EncodedPRF HashComposeTrace PrefixCBCExpansion
open CMACOneBlockSecurity (zero_iff)
open Foundations.CMACPrefixPair

theorem solution {n : ℕ} (z : B n) (hz : z≠0) (d : B n → B n) :
    let U := Probability.PMF.uniformOfFintype (B n → B n)
    let S := Probability.PMF.uniformOfFintype (B n)
    U.map (tag z d)=S.bind fun s => U.bind fun f => S.map fun t => patch z (t+d s) s t f := by
  exact Foundations.CMACPrefixPair.distribution z hz d
