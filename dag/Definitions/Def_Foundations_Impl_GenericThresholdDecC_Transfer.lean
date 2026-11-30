import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Adaptive

/-! # Concrete transfer from adjacent threshold CCA games

There are two paths of n transitions to the common middle game. The security
definition squares advantage, so the reduction loses a factor of (2*n)^2.
-/
namespace Foundations.GenericThresholdDecC.Hybrid
open SigabaNeo
noncomputable def chance (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (A : Machine 3) (bit : Bool) (r : ℕ) := outputsOne (experiment p b S E k r bit A)

def simulationSize (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ) :=
  GenericThresholdDec.Bounds.size p b S E + k + 1

noncomputable def Simulates (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (A : Machine 3) (bit : Bool) (r : ℕ) (R : Machine 2) : Prop :=
  |chance p b S E k A bit r - chance p b S E k A bit (r+1)| ≤
    |outputsOne (PKE.ccaExp b E false false R) - outputsOne (PKE.ccaExp b E false true R)|

theorem path_bound (f : ℕ → ℝ) (n : ℕ) (e : ℝ) (h : ∀ i < n, |f i-f (i+1)| ≤ e) :
    |f 0-f n| ≤ n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ |f 0-f n| + |f n-f (n+1)| := abs_sub_le .. 
      _ ≤ n*e+e := add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
      _ = _ := by push_cast;ring

theorem real_chance (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (A : Machine 3) (bit : Bool) :
    outputsOne (ThresholdDec.ccaExp p (implementation p b S E) false bit A) = chance p b S E k A bit 0 := by
  rw [real_experiment p b S E k bit A];unfold outputsOne chance outputsOne prob
  rw [PMF.toOuterMeasure_map_apply];rfl

theorem secure_of_simulators (K d : ℕ) (p : ThresholdDec.Params) (b : PKE.Params)
    (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (priv : SecretSharing.Secure (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S)
    (baseSecurity : PKE.CCASecure b E)
    (sim : ∀ (A : Machine 3) (bit : Bool) (r : ℕ), r < p.n → ∃ R : Machine 2,
      Simulates p b S E k A bit r R ∧ R.cost ≤ K*(simulationSize p b S E k + A.cost)^d)
    (margin : 2^p.secBits*(2*p.n)^2*K*(simulationSize p b S E k + 2^p.secBits)^d ≤ 2^b.secBits) :
    ThresholdDec.ADOnlyCCASecure p (implementation p b S E) := by
  intro A
  let f := chance p b S E k A
  let T := K*(simulationSize p b S E k + 2^p.secBits)^d
  let P : ℝ := 2^b.secBits
  let e := Real.sqrt (T/P)
  have hp : 0 < P := by dsimp [P];positivity
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have heq : e^2 = T/P := Real.sq_sqrt (by positivity)
  unfold IndistBits
  rw [real_chance p b S E k A false,real_chance p b S E k A true]
  change (2:ℝ)^p.secBits * (f false 0-f true 0)^2 ≤ A.cost
  by_cases big : 2^p.secBits ≤ A.cost
  · have bounds (bit : Bool) : 0 ≤ f bit 0 ∧ f bit 0 ≤ 1 := by
      refine ⟨ENNReal.toReal_nonneg,?_⟩
      exact_mod_cast ENNReal.toReal_mono ENNReal.one_ne_top (ElGamal.outer_le_one ..)
    have h₀ := bounds false
    have h₁ := bounds true
    have ha : |f false 0-f true 0| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hq := sq_le_sq' (by linarith [abs_nonneg (f false 0-f true 0)] : -(1:ℝ) ≤ |f false 0-f true 0|) ha
    rw [sq_abs,one_pow] at hq
    exact (mul_le_of_le_one_right (by positivity) hq).trans (by exact_mod_cast big)
  · have step (bit : Bool) (r : ℕ) (hr : r < p.n) : |f bit r-f bit (r+1)| ≤ e := by
      obtain ⟨R,hR,ht⟩ := sim A bit r hr
      have time : R.cost ≤ T := ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      let x := outputsOne (PKE.ccaExp b E false false R)-outputsOne (PKE.ccaExp b E false true R)
      have h : x^2 ≤ T/P := (le_div_iff₀ hp).mpr (by
        rw [mul_comm];exact (baseSecurity R).trans (by exact_mod_cast time))
      have v : |x| ≤ e := by nlinarith [sq_abs x,abs_nonneg x]
      exact hR.trans v
    have m : f false p.n = f true p.n := congrArg outputsOne (middle_experiment _ _ _ _ _ width priv A)
    have l := path_bound (f false) p.n e (step false)
    have r := path_bound (f true) p.n e (step true)
    rw [m] at l
    have habs : |f false 0-f true 0| ≤ (2*p.n)*e := by
      have h := abs_sub_le (f false 0) (f true p.n) (f true 0)
      rw [abs_sub_comm (f true p.n)] at h
      linarith
    have hq : (f false 0-f true 0)^2 ≤ ((2*p.n)*e)^2 := by
      rw [← sq_abs (f false 0-f true 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs _
    have hm : (2:ℝ)^p.secBits*(2*p.n)^2*T ≤ P := by
      dsimp only [P]
      exact_mod_cast (by simpa [T,Nat.mul_assoc] using margin :
        2^p.secBits*(2*p.n)^2*T ≤ 2^b.secBits)
    have lim : (2:ℝ)^p.secBits*((2*p.n)*e)^2 ≤ 1 := by
      rw [mul_pow,heq,← mul_assoc,mul_div_assoc',div_le_iff₀ hp,one_mul]
      exact hm
    exact ((mul_le_mul_of_nonneg_left hq (by positivity)).trans lim).trans (by exact_mod_cast A.one_le_cost)
end Foundations.GenericThresholdDecC.Hybrid
