import Definitions.Def_Foundations_ECBCTwoRates

/-! # Independent halves of the packaged ECBC key in the native PRF experiment -/
namespace Foundations.ECBCKeySplit
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion CBCFreshCollision HashComposeMachineView
open HashComposeMachineSwitch (win)
open ECBCFixedPadding (embed)
open ECBCTwoRates (table)

theorem observable (s κ m w : ℕ) (B : Machine 1) (D : PMF (Block m → Block w)) :
    let p := PRFMAC.prfParams s κ m w
    outputsOne (PRF.prfExp p (D.map PRF.applyFun) B)=win (CBCFixedView.codec m w) B (PRF.paramsWord p) D := by
  dsimp only
  rw [HashExtensionPair.obs,PRF.prfExp,PMF.bind_map,PMF.map_bind,win]
  apply congrArg (fun d : PMF Bool => prob d (·=true))
  apply congrArg (PMF.bind D)
  funext f
  unfold output
  rw [CBCFixedView.eval_oracle]
  rfl

theorem split (s κ m n w : ℕ) (hn : 0<n) (hw : w≤n) (f g : W → Block n → Block n) (B : Machine 1) :
    let p := PRFMAC.prfParams s (2*κ) m w
    let F := (uniformWord κ).map f
    let G := (uniformWord κ).map g
    let H := BlockMACForgery.family (2*κ) (fun k => ECBCCallerMachine.tag n hn w
      (CBCFixedInputs.raw (f (k.take κ))) (CBCFixedInputs.raw (g (k.drop κ))))
    outputsOne (PRF.prfExp p H B) =
      win (CBCFixedView.codec m w) B (PRF.paramsWord p) (table hw (embed hn) F G) := by
  dsimp only
  rw [←observable]
  apply congrArg outputsOne
  unfold PRF.prfExp BlockMACForgery.family table
  simp only [PMF.bind_map,PMF.map_bind,PMF.bind_bind,Function.comp_def]
  rw [show uniformWord (2*κ)=_ from (two_mul κ).symm ▸ BitString.uniformList_add κ κ]
  simp only [PMF.bind_bind,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have h := BitString.length_of_mem_support_uniformList hk
  apply congrArg (PMF.bind _)
  funext j
  simp only [Function.comp_apply]
  apply congrArg (fun O : Fin 1 × W → StateT Unit PMF W => B.runWith O (PRF.paramsWord (PRFMAC.prfParams s (2*κ) m w)) ())
  funext q u
  by_cases v : q.2.length=m
  · have rev : PRF.funWord (PRF.wordFun m q.2)=q.2 := by rw [←v,PRF.funWord_wordFun]
    simp only [PRF.evalOracle,v,if_true,List.take_left' h,List.drop_left' h,PRF.applyFun,Function.comp_def]
    rw [←rev,ECBCFixedPadding.word,PRF.wordFun_funWord]
  · simp [PRF.evalOracle,PRFMAC.prfParams,v]
end Foundations.ECBCKeySplit
