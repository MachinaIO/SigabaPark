import Definitions.Def_Foundations_CBCFixedView
import Definitions.Def_Foundations_CBCOracleTagReduction

/-! # Fixed-block CBC-MAC forgery reduced to the native block-function experiment -/
namespace Foundations.CBCFixedSecurity
open SigabaNeo Cslib Crypto Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CBCOracleTagReduction (reduction factor)
abbrev W := List Bool

theorem congr_oracle (m : ℕ) (g h : W → PMF W) (eq : ∀ x : W,x.length=m → g x=h x) :
    PRF.evalOracle m g=PRF.evalOracle m h := by
  funext q u
  by_cases hm : q.2.length=m
  · simp [PRF.evalOracle,hm,eq _ hm]
  · simp [PRF.evalOracle,hm]

theorem real (c : BlockCipher.Params) (L s : ℕ) (hn : 0<c.blockLen) (g : W → W → W)
    (width : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen → (g k x).length=c.blockLen)
    (A : Machine 1) :
    let pf := prfParams s c.keyLen (c.blockLen*(L+1)) c.blockLen
    let pb := prfParams s c.keyLen c.blockLen c.blockLen
    let B := reduction c.blockLen (L+1) (PRF.paramsWord pf) A
    PRF.prfExp pb (BlockMACForgery.family c.keyLen g) B =
      PRF.prfExp pf (BlockMACForgery.family c.keyLen (CBCFixedForgery.tag c hn g)) A := by
  dsimp only
  simp only [PRF.prfExp,BlockMACForgery.family,PMF.bind_map,Function.comp_apply]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  change (reduction c.blockLen (L+1) _ A).runWith (PRF.evalOracle c.blockLen (fun x => PMF.pure (g k x))) _ () = _
  rw [CBCOracleTagReduction.law _ _ hn (g k) (fun x hx => width k x (BitString.length_of_mem_support_uniformList hk) hx)]
  apply congrArg (fun O => A.runWith O _ ())
  exact congr_oracle _ _ _ (fun x hx => by simp [CBCOracleTagLaw.answer,hx,CBCFixedForgery.tag])

theorem random (n L s κ : ℕ) (hn : 0<n) (A : Machine 1) :
    let pf := prfParams s κ (n*(L+1)) n
    let pb := prfParams s κ n n
    let B := reduction n (L+1) (PRF.paramsWord pf) A
    |outputsOne (PRF.prfExp pb (PRF.idealFun pb) B) - outputsOne (PRF.prfExp pf (PRF.idealFun pf) A)| ≤
      (A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n) := by
  let pf := prfParams s κ (n*(L+1)) n
  let pb := prfParams s κ n n
  let e := CBCFixedInputs.embed (L:=L) hn
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let H := U.map (fun g => cbcMacFinite g ∘ e)
  let B := reduction n (L+1) (PRF.paramsWord pf) A
  have eq : PRF.prfExp pb (PRF.idealFun pb) B=PRF.prfExp pf (H.map PRF.applyFun) A := by
    unfold PRF.prfExp PRF.idealFun H
    simp only [PMF.bind_map,Function.comp_apply]
    apply congrArg (PMF.bind U)
    funext g
    change (reduction n (L+1) (PRF.paramsWord pf) A).runWith (PRF.evalOracle n (fun z => PMF.pure (CBCFixedInputs.raw g z))) _ ()=_
    rw [CBCOracleTagReduction.law n (L+1) hn (CBCFixedInputs.raw g) (fun x _ => PRF.funWord_length _)]
    apply congrArg (fun O => A.runWith O _ ())
    apply congr_oracle
    intro x hx
    have ex : PRF.funWord (PRF.wordFun (n*(L+1)) x)=x := by rw [←hx,PRF.funWord_wordFun]
    have h := CBCFixedInputs.uniform_answer hn g (PRF.wordFun (n*(L+1)) x)
    rw [ex] at h
    exact congrArg PMF.pure h
  change |outputsOne (PRF.prfExp pb _ B) - outputsOne (PRF.prfExp pf _ A)| ≤ _
  rw [eq,CBCFixedView.transfer]
  have ideal := CBCFixedView.transfer s κ (n*(L+1)) n A (Probability.PMF.uniformOfFintype (Block (n*(L+1)) → Block n))
  change outputsOne (PRF.prfExp pf (PRF.idealFun pf) A)=_ at ideal
  rw [ideal]
  exact CBCFixedView.smooth n L hn A _

theorem bound (p : Cipher.Params) (c : BlockCipher.Params) (L s : ℕ) (G : Machine) (hd : G.Deterministic)
    (hn : 0<c.blockLen) (g : W → W → W)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen)
    (A : Machine 1) :
    let n := c.blockLen
    let m := n*(L+1)
    let pm := params s c.keyLen m
    let pf := prfParams s c.keyLen m n
    let pb := prfParams s c.keyLen n n
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (CBCTagMachine.machine p c (L+1) G) (CBCFixedForgery.det p c (L+1) G hd)
    let B := machB s c.keyLen m n A
    let C := reduction n (L+1) (PRF.paramsWord pf) B
    MAC.Correct pm I ∧ C.cost ≤ factor n (L+1) (PRF.paramsWord pf)*redFactor s c.keyLen m n*A.cost ∧
      prob (MAC.forgeExp pm I A) (·=true) ≤
        |outputsOne (PRF.prfExp pb (BlockMACForgery.family c.keyLen g) C) -
         outputsOne (PRF.prfExp pb (PRF.idealFun pb) C)| +
        (B.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n) + (1/2)^n := by
  obtain ⟨correct,cost,forge⟩ := CBCFixedForgery.bound p c (L+1) s G hd hn g block A
  let B := machB s c.keyLen (c.blockLen*(L+1)) c.blockLen A
  have transfer := real c L s hn g (fun k x hk hx => (block k x hk hx).2) B
  have smooth := random c.blockLen L s c.keyLen hn B
  dsimp only at transfer smooth forge ⊢
  refine ⟨correct,?_,forge.trans ?_⟩
  · rw [Nat.mul_assoc]
    exact (CBCOracleTagReduction.cost _ _ _ _).trans (Nat.mul_le_mul_left _ cost)
  · change |_ - _| + _ ≤ |_ - _| + _ + _
    rw [←transfer]
    apply add_le_add_left
    exact (abs_sub_le _ _ _).trans (add_le_add_right smooth _)

end Foundations.CBCFixedSecurity
