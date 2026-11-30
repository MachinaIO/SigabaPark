import Definitions.Def_Foundations_CBCBranchPaths
import Definitions.Def_Foundations_CBCEncodedSecurity

/-! # Native block PRF reduction for pathwise prefix-free CBC (Theorem 6.3) -/
namespace Foundations.CBCBranchSecurity
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CBCEncodedInputs (request)
open CBCEncodedSecurity (compiled transfer)

theorem security (s κ m n L : ℕ) (hn : 0<n) (e : Block m ↪ CBCInput n L)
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
  let p := PRFMAC.prfParams s κ m n
  let b := PRFMAC.prfParams s κ n n
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let V := Probability.PMF.uniformOfFintype (Block m → Block n)
  let x := PRF.paramsWord p
  let C := compiled m n L M A x
  have real := transfer s κ m n L hn e M A enc F
  have rand := transfer s κ m n L hn e M A enc U
  have smooth := CBCBranchPaths.smooth e A x pf
  have h := CBCFixedView.transfer s κ m n A (U.map (fun g => cbcMacFinite g ∘ e))
  have id := CBCFixedView.transfer s κ m n A V
  change outputsOne (PRF.prfExp p (PRF.idealFun p) A)=_ at id
  constructor
  · rw [Nat.mul_assoc]
    exact (CBCVariableReduction.cost _ _ _ _).trans (Nat.mul_le_mul_left _ (InlineFwd.cost_fwdMachine_le _ ..))
  · dsimp only at smooth h
    rw [←h,←id] at smooth
    change PRF.prfExp b (PRF.idealFun b) C=_ at rand
    rw [←rand] at smooth
    dsimp only at real ⊢
    rw [←real]
    exact (abs_sub_le _ _ _).trans (add_le_add_right smooth _)
end Foundations.CBCBranchSecurity
