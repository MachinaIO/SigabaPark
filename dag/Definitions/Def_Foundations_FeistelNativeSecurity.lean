import Definitions.Def_Foundations_FeistelHybridChain

namespace Foundations.FeistelNativeSecurity
open SigabaNeo Cslib FeistelThreeGame FeistelAdaptiveHybrid
open FeistelKeyHybrid (Keys sources)

noncomputable def statistical (n Q : ℕ) : ℝ :=
  2*(Q.choose 2 : ℝ)*(2^n : ℝ)⁻¹+(Q.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2
noncomputable def overhead (u s k n : ℕ) (I : Impl PRF.sig) (T : ℕ) (j : Fin 3) (a : Keys k) :=
  fixFactor (BlockCipher.paramsWord (bcParams u k n)).length *
    (FeistelCacheMachine.factor T n (sources s k n I a) j * FeistelHybridChallenger.factor n)

theorem book (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (A : Machine 1) (Q : ℕ) (hQ : (A.machine.runOracle A.time (BlockCipher.paramsWord (bcParams u k n))).IsQueryBounded Q) :
    let p := bcParams u k n
    let B := FeistelThreeTape.impl u s k n I
    let pf := params s k n
    ∃ (j : Fin 3) (a : Keys k), let R := D u s k n I a j A
      R.cost≤factor u s k n I a j A*A.cost ∧
      |CBC.bcAdv p B A|≤3*|outputsOne (PRF.prfExp pf (PRF.realFun pf I) R)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) R)|+
        (Q:ℝ)^2/2^n+(Q:ℝ)^2/(2*(2^n:ℝ)^2) := by
  dsimp only
  obtain ⟨j,a,hr,h⟩ := FeistelHybridChain.bound u s k n I hn hf A Q hQ
  refine ⟨j,a,hr,h.trans ?_⟩
  rw [add_assoc]
  apply add_le_add_right
  have he : 2*(Q.choose 2:ℝ)≤(Q:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using CTR.two_mul_choose_two_le Q : 2*Q.choose 2≤Q^2)
  have hh : (Q.choose 2:ℝ)≤(Q:ℝ)^2/2 := by linarith
  calc
    _ ≤ (Q:ℝ)^2*(2^n : ℝ)⁻¹+((Q:ℝ)^2/2)*((2^n:ℝ)⁻¹)^2 := by gcongr
    _ = _ := by ring_nf

private theorem combine (w v f e c : ℝ) (wp : 0≤w) (wrap : |v|≤3*|f|+e) (term : 4*w*(3*|f|)^2≤c)
    (stat : 4*w*e^2≤1) (one : 1≤c) : w*v^2≤c := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) wrap 2
  rw [sq_abs] at sq
  have v' : (3*|f|+e)^2≤2*((3*|f|)^2+e^2) := by nlinarith only [sq_nonneg (3*|f|-e)]
  linarith only [mul_le_mul_of_nonneg_left (sq.trans v') wp,term,stat,one]

theorem secure (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n)
    (hw : PRF.WellFormed (params s k n) I) (hf : PRF.Secure (params s k n) I)
    (level : ∀ T≤FeistelHybridChallenger.factor n*2^u,∀ j a,36*2^u*overhead u s k n I T j a≤2^s)
    (birthday : 4*(2:ℝ)^u*(statistical n (2^u))^2≤1) :
    BlockCipher.Secure (bcParams u k n) (FeistelThreeTape.impl u s k n I) := by
  intro A
  let p := bcParams u k n
  let B := FeistelThreeTape.impl u s k n I
  let val := CBC.bcAdv p B A
  let w : ℝ := 2^u
  have wp : 0≤w := by dsimp [w];positivity
  change w*val^2≤A.cost
  by_cases hc : A.cost≤2^u
  · have ht : A.time≤2^u := (show A.time≤A.cost from Nat.le_add_right ..).trans hc
    obtain ⟨j,a,hr,h⟩ := FeistelHybridChain.bound u s k n I hn hw A A.time
      (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time _).1
    let T := (FeistelHybridChallenger.machine n A).time
    let V := overhead u s k n I T j a
    let R := D u s k n I a j A
    let pf := params s k n
    let f := outputsOne (PRF.prfExp pf (PRF.realFun pf I) R)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) R)
    let e := statistical n A.time
    have hb : T≤FeistelHybridChallenger.factor n*2^u :=
      (show T≤(FeistelHybridChallenger.machine n A).cost from Nat.le_add_right ..).trans
        ((FeistelHybridChallenger.cost ..).trans (Nat.mul_le_mul_left _ hc))
    have cost : R.cost≤V*A.cost := hr
    have pos : 0<V := by
      by_contra! bad
      have z : V=0 := by omega
      rw [z,Nat.zero_mul] at cost
      have := R.one_le_cost;omega
    have l : 36*w*(V:ℝ)≤2^s := by dsimp only [w,V];exact_mod_cast level T hb j a
    have sec : (2:ℝ)^s*f^2≤R.cost := hf R
    have le : (R.cost:ℝ)≤(V:ℝ)*A.cost := by exact_mod_cast cost
    have term : 4*w*(3*|f|)^2≤A.cost := by
      apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0<(V:ℝ))
      rw [mul_pow,sq_abs]
      calc
        _ = (36*w*V)*f^2 := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans (sec.trans le)
    have ep : 0≤e := by dsimp [e,statistical];positivity
    have em : e ≤ statistical n (2^u) := by dsimp [e,statistical];gcongr
    have et := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep em 2) (by positivity : 0≤4*w)).trans birthday
    have wrap : |val|≤3*|f|+e := h
    exact combine w val f e A.cost wp wrap term et (by exact_mod_cast A.one_le_cost)
  · have unitBound (m : PMF (List Bool × Unit)) : 0≤outputsOne m ∧ outputsOne m≤1 := by
      rw [MultiKeyChallenge.probability]
      exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (m.map Prod.fst) [true])⟩
    have hval : |val|≤1 := by
      unfold val CBC.bcAdv
      apply abs_le.mpr
      have a := unitBound (BlockCipher.bcExp p (BlockCipher.realPerm p B) A)
      have b := unitBound (BlockCipher.bcExp p (BlockCipher.idealPerm p) A)
      constructor <;> linarith [a.1,a.2,b.1,b.2]
    have h := pow_le_pow_left₀ (abs_nonneg _) hval 2
    rw [sq_abs,one_pow] at h
    have big : w≤A.cost := by dsimp only [w];exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hc)
    exact (mul_le_mul_of_nonneg_left h wp).trans (by simpa using big)

end Foundations.FeistelNativeSecurity
