import Definitions.Def_Foundations_CBCFixedView
import Definitions.Def_Foundations_BlockMACForgery
import Definitions.Def_Foundations_CMACSeedMixture

/-! # Single-key complete-block CMAC forgery in terms of the underlying block function -/
namespace Foundations.CMACBaseView
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACOneBlockSecurity (test tag trace)
open PRFMAC.TapeRed (machB redFactor)

open CMACSeedMixture (average conversion)
theorem gap (s κ n : ℕ) (B : Machine 1) (r : List Bool) (hr : r.length+1=n)
    (g : List Bool → Block n → Block n) :
    let p := PRFMAC.prfParams s κ n n
    let D := CBCFixedView.trees n n B (PRF.paramsWord p)
    let d := CMACMaskPermutation.permutation r hr
    let K := (uniformWord κ).map g
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let P := D.map (test d)
    let win := fun F => prob (experiment P F) (·=true)
    (∀ t ∈ P.support,∀ f,(transcript f t).2.length ≤ B.time+1) ∧
      |outputsOne (PRF.prfExp p (BlockMACForgery.family κ (fun k => CBCFixedInputs.raw (tag d (g k)))) B) -
        outputsOne (PRF.prfExp p (PRF.idealFun p) B)| ≤ |win K-win U| + (B.time:ℝ)/2^n := by
  let p := PRFMAC.prfParams s κ n n
  let D := CBCFixedView.trees n n B (PRF.paramsWord p)
  let pg := program (CBCFixedView.codec n n) B (PRF.paramsWord p)
  let d := CMACMaskPermutation.permutation r hr
  let K := (uniformWord κ).map g
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  have lim (ω) (f : Block n → Block n) : (transcript f (ProbOracleComp.fixCoins pg ω)).2.length ≤ B.time := by
    rw [←HashComposeTrace.erases];simpa [pg] using clock (CBCFixedView.codec n n) B (PRF.paramsWord p) ω f
  constructor
  · intro t ht f
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨ω,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    rw [(trace d _ f).2];exact Nat.succ_le_succ (lim ω _)
  · have real := CBCFixedView.transfer s κ n n B (K.map (tag d))
    have ideal := CBCFixedView.transfer s κ n n B U
    have id : (K.map (tag d)).map PRF.applyFun=BlockMACForgery.family κ
        (fun k => CBCFixedInputs.raw (tag d (g k))) := by
      simp only [K,BlockMACForgery.family,PMF.map_comp];rfl
    rw [id] at real
    change outputsOne (PRF.prfExp p (PRF.idealFun p) B)=prob (experiment D U) (·=true) at ideal
    change |outputsOne _-outputsOne _| ≤ |prob (experiment (D.map (test d)) K) (·=true) -
      prob (experiment (D.map (test d)) U) (·=true)| + _
    rw [real,ideal,conversion,conversion]
    let value := fun F => prob (experiment D F) (·=true)
    have h : |value (U.map (tag d))-value U| ≤ (B.time:ℝ)/2^n :=
      average d (ProbOracleComp.coinLaw pg) (ProbOracleComp.fixCoins pg) B.time lim
    have tri := abs_sub_le (value (K.map (tag d))) (value (U.map (tag d))) (value U)
    change |value (K.map (tag d))-value U| ≤ |value (K.map (tag d))-value (U.map (tag d))|+_
    linarith only [tri,h]
end Foundations.CMACBaseView
