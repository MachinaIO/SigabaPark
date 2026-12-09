import Definitions.Def_Foundations_ECBCMixedDomain

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch
open Foundations.ECBCMixedDomain

theorem solution {M : Type} [Fintype M] [DecidableEq M] {n w L : ℕ} (hw : w≤n) (e : M ↪ Input n L) (F G : PMF (Block n → Block n))
    (c : Codec M (Block w)) (A : Machine 1) (x : W) (space : L*A.time<2^n) (δ η : ℝ) (hd : 0≤δ) (he : 0≤η)
    (hF : ECBCTwoRates.advantage ((L+1)*A.time) F δ) (hG : ECBCTwoRates.advantage A.time G η) :
    let R := Probability.PMF.uniformOfFintype (M → Block w)
    |win c A x (table hw e F G)-win c A x R|≤
      η+(δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n) := by
  exact Foundations.ECBCMixedDomain.bound hw e F G c A x space δ η hd he hF hG
