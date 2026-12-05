import Definitions.Def_Foundations_CMACMixedForgery

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeMachineView Foundations.CMACMixedForgery
open Foundations.HashComposeMachineSwitch (win)
open Foundations.ECBCMixedRouter (checker)
open scoped ENNReal

theorem solution (bits T w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W)
    (hr : r.length+1=c.blockLen) (G : Machine) (hd : G.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (Turing.MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) (δ : ℝ) (hd₁ : 0≤δ)
    (base : advantage (1+(T/c.blockLen+1)*(checker (CMACMixedPackage.params bits c.keyLen T) T w A).time)
      ((uniformWord c.keyLen).map g) δ) :
    let pm := CMACMixedPackage.params bits c.keyLen T
    let I := CMACCallerCorrect.system bits T p c (r++[true]) G w hd
    let B := checker pm T w A
    B.cost≤TRelay.tFactor (ECBCMixedRouter.router T w) (MAC.paramsWord pm).length*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤ δ+loss c.blockLen T B.time+(1/2)^w := by
  let pm := CMACMixedPackage.params bits c.keyLen T
  let B := checker pm T w A
  let H := CMACTruncatedGame.tag (T:=T) hn (r++[true]) w
  let F := (uniformWord c.keyLen).map g
  let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
  have valid (x : W) : MAC.IsMsg pm x ↔ x.length≤T := by
    change x.length ∈ Finset.range (T+1) ↔ _
    simp
  have real := CMACMixedPackage.game bits T w p c (r++[true]) G hd hn hw g block A
  have hi := ECBCMixedGuess.ideal T w pm valid A
  have hii := ENNReal.toReal_mono (by simp : ((2:ℝ≥0∞)^w)⁻¹ ≠ ⊤) hi
  have ideal : win (ECBCMixedForgery.codec T w) B [] V ≤ (1/2:ℝ)^w := by
    rw [ECBCMixedForgery.test pm valid A V,CarterWegman.prob_true]
    simpa only [ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,one_div,inv_pow,V] using hii
  have gap := compare hn hw r hr (ECBCMixedForgery.codec T w) B [] F δ hd₁ base
  have h := (sub_le_iff_le_add.mp ((le_abs_self _).trans gap)).trans (add_le_add_right ideal _)
  refine ⟨ECBCMixedRouter.cost ..,?_⟩
  dsimp only at real ⊢
  rw [real]
  rw [ECBCMixedForgery.test pm valid A (F.map H),PMF.bind_map] at h
  exact h
