import Definitions.Def_Foundations_CMACMixedPackage

/-! # Strong-forgery bound for arbitrary mixed-length CMAC messages
Each fixed coin tape of the checker induces an adaptive block-oracle test.
The bound charges its single seed call and all message-block calls. -/
namespace Foundations.CMACMixedForgery
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashComposeMachineSwitch (win)
open ECBCMixedRouter (checker)
open scoped ENNReal
noncomputable def loss (n T Q : ℕ) : ℝ :=
  ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n)+12*((Q+1).choose 2:ℝ)/2^n
noncomputable def advantage {n : ℕ} (N : ℕ) (F : PMF (Block n → Block n)) (δ : ℝ) :=
  ∀ t : Tree (Block n) (Block n), (∀ g,(transcript g t).2.length≤N) →
    |CMACTruncatedGame.win F t-CMACTruncatedGame.win (Probability.PMF.uniformOfFintype _) t|≤δ
theorem compare {n T w : ℕ} (hn : 0<n) (hw : w≤n) (r : W) (hr : r.length+1=n)
    (c : Codec (Relay.WordLe T) (Block w)) (A : Machine 1) (x : W) (F : PMF (Block n → Block n))
    (δ : ℝ) (hd : 0≤δ) (base : advantage (1+(T/n+1)*A.time) F δ) :
    |win c A x (F.map (CMACTruncatedGame.tag (T:=T) hn (r++[true]) w))-
      win c A x (Probability.PMF.uniformOfFintype _)|≤δ+loss n T A.time := by
  classical
  let H := CMACTruncatedGame.tag (T:=T) hn (r++[true]) w
  let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
  have cv := view c A x F H
  have iv := view c A x V id
  unfold win
  rw [CarterWegman.prob_true,CarterWegman.prob_true,PMF.bind_map]
  change |((F.bind (fun k => output c A x (H k))) true).toReal-((V.bind (fun f => output c A x (id f))) true).toReal|≤_
  rw [cv,iv]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by unfold loss;positivity)
  intro ω
  let a := ProbOracleComp.fixCoins (program c A x) ω
  have cap (f) : (transcript f a).2.length≤A.time := by
    rw [←HashComposeTrace.erases];simpa [a] using clock c A x ω f
  let t := CMACTruncatedGame.test hn (r++[true]) a
  have step (g) := CMACTruncatedGame.execution hn (r++[true]) a g
  have bound := (abs_sub_le (CMACTruncatedGame.win F t) (CMACTruncatedGame.win (Probability.PMF.uniformOfFintype _) t) (CMACTruncatedGame.win V a)).trans (add_le_add
    (base t (fun g => (step g).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cap _)) _)))
    (CMACTruncatedGame.smooth hn hw r hr a A.time cap))
  change |((F.map (fun g => (transcript (H g) a).1)) true).toReal-
    ((V.map (fun f => (transcript f a).1)) true).toReal|≤_
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  simpa only [CMACTruncatedGame.win,prob,t,(step _).1,H,Set.preimage,Set.mem_singleton_iff,V,loss] using bound

end Foundations.CMACMixedForgery
