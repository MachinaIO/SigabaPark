import Definitions.Def_Foundations_CBCEncodedSecurity

open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (request)
open Foundations.CBCEncodedSecurity

theorem solution (s κ m n L : ℕ) (hn : 0<n) (e : Block m ↪ CBCInput n L)
    (pf : ∀ x y : Block m,x≠y → ¬(cbcInputBlocks (e x)).IsPrefix (cbcInputBlocks (e y)))
    (M : Machine) (A : Machine 1) (enc : ∀ q : W,q.length≤A.time → M.run q=PMF.pure (request e q))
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
  exact Foundations.CBCEncodedSecurity.security s κ m n L hn e pf M A enc F
