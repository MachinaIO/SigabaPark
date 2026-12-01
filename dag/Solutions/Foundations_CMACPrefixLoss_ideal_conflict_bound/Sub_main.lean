import Definitions.Def_Foundations_CMACPrefixLoss

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion RandomPrefixGuard
open Foundations.CMACPrefixLoss

theorem solution {n L : ℕ} (a : Tree (Input n L) (Block n)) (Q : ℕ)
    (limit : ∀ g,(transcript g a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Input n L → Block n)
    |win (U.map cbcMacFinite) a-win V a| ≤ (Q:ℝ)^2*(L:ℝ)^2/(2*2^n)+loss a := by
  exact Foundations.CMACPrefixLoss.smoothing a Q limit
