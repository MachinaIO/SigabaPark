import Definitions.Def_Foundations_RandomNonceNativeSecurity

namespace Foundations.RandomNonceUniform
open SigabaNeo Cslib CSM NonceSealTape RandomNonceNativeSecurity
open RandomNonceCipher (params)

theorem prf_mono (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (e : ℕ) {t u a c : ℕ} (ht : t≤u) (ha : a≤c) :
    prfBudget s F E t e a≤prfBudget s F E u e c := by
  unfold prfBudget
  have hn : RandomNoncePRFTape.scale E t F.inLen F.outLen e≤RandomNoncePRFTape.scale E u F.inLen F.outLen e := by
    dsimp [RandomNoncePRFTape.scale,RandomNonceChallengeTape.span];omega
  have hp : RandomNonceChallengeTape.budget E t F.inLen≤RandomNonceChallengeTape.budget E u F.inLen := by
    dsimp only [RandomNonceChallengeTape.budget,glueBudget,width,RandomNonceChallengeTape.span,MultiKeyQueryTape.bound]
    gcongr
  have hs : RandomNonceResponseTape.budget (RandomNoncePRFTape.scale E t F.inLen F.outLen e) e ≤
      RandomNonceResponseTape.budget (RandomNoncePRFTape.scale E u F.inLen F.outLen e) e := by
    dsimp only [RandomNonceResponseTape.budget,glueBudget,width,Carry.onFirstFactor];gcongr
  have hwork : RandomNoncePRFMachine.work E t F.inLen F.outLen e≤RandomNoncePRFMachine.work E u F.inLen F.outLen e := by
    dsimp only [RandomNoncePRFMachine.work];gcongr
  gcongr

theorem ss_mono (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (R e : ℕ) {t u a c : ℕ} (ht : t≤u) (ha : a≤c) :
    ssBudget s F E t R e a≤ssBudget s F E u R e c := by
  have hn : RandomNonceExposeMachine.scale E t F.inLen R≤RandomNonceExposeMachine.scale E u F.inLen R := by
    dsimp [RandomNonceExposeMachine.scale];omega
  have hwork : RandomNonceExposeMachine.work E t F.inLen R≤RandomNonceExposeMachine.work E u F.inLen R := by
    dsimp only [RandomNonceExposeMachine.work,RandomNonceExposeWire.preBound,RandomNonceExposeWire.postBound,
      glueBudget,width,Carry.onFirstFactor,MultiKeyQueryTape.bound]
    gcongr
  have hd : adapterBudget s F E t R a≤adapterBudget s F E u R c := by unfold adapterBudget;gcongr
  exact Nat.mul_le_mul (MultiKeyUniform.mono E R e hd) hd

theorem error_term (k : ℕ) (w x adv : ℝ) (cost : ℕ) (hw : 0≤w) (hx : 0≤x)
    (h₁ : (2:ℝ)^k*adv^2≤cost) (h₂ : w*x^2*cost≤2^k) : w*(x*|adv|)^2≤1 := by
  apply le_of_mul_le_mul_left (a:= (2:ℝ)^k) _ (by positivity)
  rw [mul_one,mul_pow,sq_abs]
  calc
    _ = (w*x^2)*((2:ℝ)^k*adv^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂

theorem three (w a x y z : ℝ) (hw : 0≤w) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (h : |a|≤x+y+z) (h₁ : 9*w*x^2≤1) (h₂ : 9*w*y^2≤1) (h₃ : 9*w*z^2≤1) : w*a^2≤1 := by
  have hs := pow_le_pow_left₀ (abs_nonneg a) h 2
  rw [sq_abs] at hs
  have sum : (x+y+z)^2≤3*(x^2+y^2+z^2) := by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  have := mul_le_mul_of_nonneg_left (hs.trans sum) hw
  linarith only [this,h₁,h₂,h₃]

theorem secure (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hw : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (hf : PRF.Secure F I) (he : Cipher.SemanticallySecure E J)
    (hbirthday : 9*(2:ℝ)^s*(2*(((2^s : ℕ).choose 2 : ℝ)/(2^F.inLen)))^2≤1)
    (hprf : 36*2^s*prfBudget s F E (2^s) (J.machine Cipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hss : 9*2^s*(2^s)^2*ssBudget s F E (2^s) (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost (2^s)≤2^E.secBits) :
    CPACipher.CPASecure (params s F E) (RandomNonceCipher.impl s F E I J) := by
  intro A
  let p := params s F E
  let M := RandomNonceCipher.impl s F E I J
  let real := fun b => outputsOne (CPACipher.cpaExp p (Cipher.enc p M) b A)
  change (2:ℝ)^s*(real false-real true)^2≤A.cost
  have prob01 (b) : 0≤real b ∧ real b≤1 := by
    unfold real
    rw [MultiKeyChallenge.probability]
    exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((CPACipher.cpaExp p (Cipher.enc p M) b A).map Prod.fst) [true])⟩
  by_cases hc : A.cost≤2^s
  · by_cases hz : A.time=0
    · have eq : real false=real true := by
        dsimp only [real,CPACipher.cpaExp,Machine.runWith]
        rw [hz]
        rfl
      simp [eq]
    have ht := (show A.time≤A.cost from Nat.le_add_right ..).trans hc
    obtain ⟨b,j,hB,hC,hadv⟩ := bound s F E I J hw hk A (Nat.pos_of_ne_zero hz)
    let B := RandomNoncePRFMachine.machine s F E J b A
    let C := RandomNonceSingleGame.single s F E J A j
    let f := outputsOne (PRF.prfExp F (PRF.realFun F I) B)-outputsOne (PRF.prfExp F (PRF.idealFun F) B)
    let e := outputsOne (Cipher.ssExp E J false C)-outputsOne (Cipher.ssExp E J true C)
    let x := 2*((A.time.choose 2:ℝ)/2^F.inLen)
    have hxs : x ≤ 2*(((2^s:ℕ).choose 2:ℝ)/2^F.inLen) := by dsimp [x];gcongr
    have hx : 0≤x := by dsimp [x];positivity
    have hx' : 9*(2:ℝ)^s*x^2≤1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxs 2) (by positivity)).trans hbirthday
    have h₁ : 36*2^s*B.cost≤2^F.secBits :=
      (Nat.mul_le_mul_left _ (hB.trans (prf_mono _ _ _ _ ht hc))).trans hprf
    have h₂ : 9*2^s*A.time^2*C.cost≤2^E.secBits :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)) (hC.trans (ss_mono _ _ _ _ _ ht hc))).trans hss
    have pf : 9*(2:ℝ)^s*(2*|f|)^2≤1 := by
      apply error_term F.secBits _ _ _ B.cost (by positivity) (by norm_num) (hf B)
      rw [show 9*(2:ℝ)^s*2^2=36*2^s by ring]
      exact_mod_cast h₁
    have ss : 9*(2:ℝ)^s*((A.time:ℝ)*|e|)^2≤1 := by
      apply error_term E.secBits _ _ _ C.cost (by positivity) (by positivity) (he C)
      exact_mod_cast h₂
    apply (three ((2:ℝ)^s) (real false-real true) x (2*|f|) ((A.time:ℝ)*|e|) (by positivity) hx (by positivity) (by positivity) hadv hx' pf ss).trans
    exact_mod_cast A.one_le_cost
  · have hd : |real false-real true|≤1 := abs_le.mpr ⟨by linarith [(prob01 false).1,(prob01 true).2],by linarith [(prob01 false).2,(prob01 true).1]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,one_pow] at h
    have big : (2:ℝ)^s≤A.cost := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hc)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^s)).trans (by simpa using big)

end Foundations.RandomNonceUniform
