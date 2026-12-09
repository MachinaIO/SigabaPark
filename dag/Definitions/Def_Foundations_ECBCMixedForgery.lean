import Definitions.Def_Foundations_ECBCMixedChecker

/-! Strong forgery of padded and truncated ECBC over all admitted bit lengths. -/
namespace Foundations.ECBCMixedForgery
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashComposeMachineSwitch (win)
open PRFMAC
open ECBCMixedPackage (raw)
open ECBCMixedRouter (checker)
open scoped ENNReal

def codec (T w : ℕ) : Codec (Relay.WordLe T) (Block w) :=
  WordHashEncoder.target T ⟨PRF.funWord, fun _ _ h => by simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun w) h⟩

theorem test {T w : ℕ} (p : MAC.Params) (valid : ∀ x,MAC.IsMsg p x ↔ x.length≤T)
    (A : Machine 1) (D : PMF (Relay.WordLe T → Block w)) :
    win (codec T w) (checker p T w A) [] D =
      prob (D.bind fun f => gameWith p (fun x => PMF.pure (raw f x)) A) (·=true) := by
  unfold win
  apply congrArg (fun μ : PMF Bool => prob μ (·=true))
  apply congrArg (PMF.bind D)
  funext f
  have eq : (codec T w).wordOracle (fun m => (StateT.lift (PMF.pure (f m)) : StateT Unit PMF _)) =
      ECBCMixedChecker.oracle f := by
    funext q s
    by_cases h : q.2.length≤T <;>
      simp [codec,WordHashEncoder.target,WordHashEncoder.codec,OracleCodec.wordOracle,h,raw,ECBCMixedChecker.oracle,
        StateT.lift,Functor.map,StateT.map,StateT.pure] <;> first | rfl | simp [StateT.lift,PMF.bind_pure_comp]
  unfold output
  rw [eq,ECBCMixedChecker.run p valid,PMF.map_comp]
  convert PMF.map_id _ using 2
  funext b
  cases b <;> rfl

def parameters (bits L : ℕ) (c : BlockCipher.Params) : MAC.Params :=
  ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩

theorem bound (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (f g : W → Block c.blockLen → Block c.blockLen)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (f k) x)))
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) (δ η : ℝ) (hd₁ : 0≤δ) (he₁ : 0≤η)
    (space : (L+1)*(checker (parameters bits L c) (c.blockLen*L) w A).time<2^c.blockLen)
    (hF : ECBCTwoRates.advantage ((L+2)*(checker (parameters bits L c) (c.blockLen*L) w A).time) ((uniformWord c.keyLen).map f) δ)
    (hG : ECBCTwoRates.advantage (checker (parameters bits L c) (c.blockLen*L) w A).time ((uniformWord c.keyLen).map g) η) :
    let pm := parameters bits L c
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (ECBCCallerMachine.machine p c L w G E)
      (ECBCCallerPackage.det p c L w G E hd ed)
    let B := checker pm (c.blockLen*L) w A
    let Q := B.time
    B.cost≤TRelay.tFactor (ECBCMixedRouter.router (c.blockLen*L) w) (MAC.paramsWord pm).length*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        η+(δ+(Q:ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^c.blockLen)+(Q.choose 2:ℝ)/2^c.blockLen)+(1/2)^w := by
  let pM : MAC.Params := ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩
  let T := c.blockLen*L
  let B := checker pM T w A
  have valid (x : W) : MAC.IsMsg pM x ↔ x.length≤T := by
    change x.length ∈ Finset.range (T+1) ↔ _
    simp
  have real := ECBCMixedPackage.game bits L w p c G E hd ed hn hw f g inner outer A
  let U := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
  have hi := ECBCMixedGuess.ideal T w pM valid A
  have hii := ENNReal.toReal_mono (by simp : ((2:ℝ≥0∞)^w)⁻¹ ≠ ⊤) hi
  have ideal : win (codec T w) B [] U≤(1/2:ℝ)^w := by
    rw [test pM valid A U,CarterWegman.prob_true]
    simpa only [ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,one_div,inv_pow,U] using hii
  have h := ECBCMixedDomain.bound hw (ECBCMixedWire.embed (L:=L) hn)
    ((uniformWord c.keyLen).map f) ((uniformWord c.keyLen).map g) (codec T w) B [] space δ η hd₁ he₁ hF hG
  refine ⟨ECBCMixedRouter.cost ..,?_⟩
  dsimp only [parameters] at real ⊢
  rw [real,←test pM valid]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans h)).trans (add_le_add_right ideal _)
end Foundations.ECBCMixedForgery
