import Definitions.Def_Foundations_CBCBranchSecurity

open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (request)
open CBCEncodedSecurity (compiled transfer)
open Foundations.CBCBranchSecurity

theorem solution (s κ m n L : ℕ) (hn : 0<n) (e : Block m ↪ CBCInput n L)
    (M : Machine) (A : Machine 1) (enc : ∀ q : W,q.length≤A.time → M.run q=PMF.pure (request e q))
    (pf : CBCBranchPaths.Paths e A (PRF.paramsWord (PRFMAC.prfParams s κ m n)))
    (F : PMF (Block n → Block n)) :
    let p := PRFMAC.prfParams s κ m n
    let b := PRFMAC.prfParams s κ n n
    let H := (F.map (fun g => cbcMacFinite g ∘ e)).map PRF.applyFun
    let x := PRF.paramsWord p
    let C := compiled m n L M A x
    C.cost≤CBCVariableReduction.factor n L x * KeyedMachineRelay.overhead M A.time (n*L+1) n * A.cost ∧
      |outputsOne (PRF.prfExp p H A)-outputsOne (PRF.prfExp p (PRF.idealFun p) A)| ≤
        |outputsOne (PRF.prfExp b (F.map PRF.applyFun) C)-outputsOne (PRF.prfExp b (PRF.idealFun b) C)|+
        (A.time:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
  exact Foundations.CBCBranchSecurity.security s κ m n L hn e M A enc pf F
