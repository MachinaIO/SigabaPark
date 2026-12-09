import Definitions.Def_Foundations_NonceCBCBirthday

namespace Foundations.NonceCBCSharpSecurity
open SigabaNeo Cslib Probability.PMF CBC NonceCBCHybrids
open NonceCBCBlockHost (challenger)
open NonceSealTape (W)

theorem perm_bound (p : Cipher.Params) (n ℓ : ℕ)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg ≤ ℓ)
    (P : ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (List Bool)) {T : ℕ}
    (hT : P.IsQueryBounded T) :
    |((gPerm p n false P) [true]).toReal - ((gPerm p n true P) [true]).toReal| ≤
      2 * (((ℓ * T).choose 2 * 2 : ℕ) / 2 ^ n : ℝ) := by
  have hb : ∀ b, |((gPerm p n b P) [true]).toReal -
      (((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).map Prod.fst) [true]).toReal| ≤
      (((ℓ * T).choose 2 * 2 : ℕ) / 2 ^ n : ℝ) := by
    intro b
    have h1 := perm_fun_le p n b P (isQueryBounded_Ps p n ℓ b hv P hT)
    have h2 := lazy_fresh_le p n b P
    rw [← fun_eq_lazy] at h2
    have h3 : ((ProbOracleComp.runWith freshF (Ps p n b P) ([], false)).toOuterMeasure
        {x | x.2.2 = true}).toReal ≤ ((ℓ * T).choose 2 : ℝ) / 2 ^ n := by
      rw [runWith_freshF_Ps]
      apply toReal_bound (ℓ*T) 0 n _ (by simpa using NonceCBCBirthday.fresh p n ℓ b hv P (costBounded_of_queryBounded ℓ hT)) |>.trans_eq
      simp
    have e : (((ℓ * T).choose 2 * 2 : ℕ) / 2 ^ n : ℝ) =
        ((ℓ * T).choose 2 : ℝ) / 2 ^ n + ((ℓ * T).choose 2 : ℝ) / 2 ^ n := by
      push_cast; ring
    rw [e]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3]
  have h0 := hb false
  have h1 := hb true
  rw [fresh_indep] at h0
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

theorem bound (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) (A : Machine 1) (Q : ℕ)
    (hQ : ProbOracleComp.IsQueryBounded (A.machine.runOracle A.time (NonceCipher.paramsWord (NonceCBCKeyWire.params s F q E))) Q) :
    let p := NonceCBCKeyWire.params s F q E
    let M := NonceCBCCipher.impl s F q E L I B
    let J := CBCChain.impl E q L B
    ∃ (b d : Bool) (k : W), k.length=q.keyLen ∧
      let C := NonceCBCMaskHost.challenger p E q L k B b A
      let D := challenger p E J q.blockLen L d A
      C.cost≤NonceCBCMaskHost.workload p E q L A.time (B.machine BlockCipher.Alg.enc).cost A.cost ∧
      D.cost≤blockBudget p E q.blockLen L A.time (J.machine Cipher.Alg.enc).cost A.cost ∧
      |outputsOne (NonceCipher.ncpaExp p M false A)-outputsOne (NonceCipher.ncpaExp p M true A)|≤
        2*|outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)|+
        2*|bcAdv q B D|+2*((Q:ℝ)^2*(L:ℝ)^2)/2^q.blockLen := by
  intro p M J
  let f := fun b => outputsOne (MaskedNonceCBC.game p q B (PRF.realFun F I) b A)
  let g := fun b => outputsOne (MaskedNonceCBC.game p q B (PRF.idealFun F) b A)
  let C := fun b => challenger p E J q.blockLen L b A
  let i := fun b => outputsOne (BlockCipher.bcExp q (BlockCipher.idealPerm q) (C b))
  have fr (b) : outputsOne (NonceCipher.ncpaExp p M b A)=f b := by
    rw [←NonceCBCGame.real s F q E L I B hf hc ho ml md];exact NonceChallengeSecurity.erase _ _
  have gr (b) : g b=outputsOne (BlockCipher.bcExp q (BlockCipher.realPerm q B) (C b)) :=
    NonceCBCBlockHost.real p E q F L B hc rfl ho hk rfl ml md b A
  have ii (b) : i b=_ := ideal p E q J L rfl ml md b A
  have calls : ProbOracleComp.IsQueryBounded (NoncePairReduction.program p q.blockLen A) Q := by
    unfold NoncePairReduction.program
    rw [← bind_pure_comp]
    exact OracleComp.IsCostBounded.bind (NoncePairReduction.calls p q.blockLen hQ []) (m := 0) (fun _ => .pure _ _)
  have stat := perm_bound E q.blockLen L ml (NoncePairReduction.program p q.blockLen A) calls
  rw [←ii false,←ii true] at stat
  have maximal (v : Bool → ℝ) : ∃ b, ∀ c,v c≤v b := by
    by_cases h : v false≤v true
    · exact ⟨true,fun c => by cases c <;> first | exact h | rfl⟩
    · exact ⟨false,fun c => by cases c <;> first | rfl | exact le_of_not_ge h⟩
  obtain ⟨b,hb⟩ := maximal (fun b => |f b-g b|)
  obtain ⟨d,hd⟩ := maximal (fun d => |g d-i d|)
  obtain ⟨k,hk',hcost,hgap⟩ := NonceCBCMaskHost.gap p E q F L I B hc hf rfl ho ml md b A
  refine ⟨b,d,k,hk',hcost,block_cost ..,?_⟩
  rw [fr,fr]
  have cd : |bcAdv q B (C d)|=|g d-i d| := by rw [gr];rfl
  change _ ≤ _ + 2*|bcAdv q B (C d)|+_
  rw [cd]
  have ab := abs_sub_le (f false) (g false) (f true)
  have bc := abs_sub_le (g false) (i false) (f true)
  have ef := abs_sub_le (i false) (i true) (f true)
  have fg := abs_sub_le (i true) (g true) (f true)
  rw [abs_sub_comm (i true) (g true),abs_sub_comm (g true) (f true)] at fg
  change |f b-g b|≤_ at hgap
  have pair : (((L*Q).choose 2*2 : ℕ) : ℝ) ≤ (L*Q:ℝ)^2 := by
    have e := CTR.two_mul_choose_two_le (L*Q)
    rw [Nat.mul_comm 2] at e
    push_cast
    rw [pow_two]
    exact_mod_cast e
  have loss : 2*((((L*Q).choose 2*2 : ℕ):ℝ)/2^q.blockLen) ≤ 2*((Q:ℝ)^2*(L:ℝ)^2)/2^q.blockLen := by
    rw [←mul_div_assoc]
    gcongr
    exact pair.trans_eq (by ring)
  linarith [hb false,hb true,hd false,hd true]

end Foundations.NonceCBCSharpSecurity
