import Definitions.Def_Foundations_CBCWireSecurity

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashComposeMachineSwitch (win)
open CBCWireCodec (codec)
open CBCWireReduction (compiled factor)
open Foundations.CBCWireSecurity

theorem solution (s κ n L Q : ℕ) (hn : 0<n) (A : Machine 1) (x : W) (safe : Safe (L:=L) hn A x Q)
    (F : PMF (Block n → Block n)) :
    let b := PRFMAC.prfParams s κ n n
    let C := compiled n L A x
    let c := codec n L hn
    let V := Probability.PMF.uniformOfFintype (CBCInput n L → Block n)
    C.cost≤factor n L A x*A.cost ∧
      |win c A x (F.map cbcMacFinite)-win c A x V| ≤
      |outputsOne (PRF.prfExp b (F.map PRF.applyFun) C)-outputsOne (PRF.prfExp b (PRF.idealFun b) C)|+
        (Q:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  exact Foundations.CBCWireSecurity.security s κ n L Q hn A x safe F
