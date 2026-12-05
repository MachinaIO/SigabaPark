import Definitions.Def_Foundations_ThresholdGapExposureBound

/-! Fixed thresholds give a bound for every raw adversary. The exact
full-threshold count also rules out a uniform polynomial upper bound for
the number of branches of this particular roster enumeration. -/
namespace Foundations.ThresholdGapRosterBarrier
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open ThresholdGapRawSecurity (bounded)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

theorem fixed (D : DefaultPair p) (l u : ℕ) (ht : p.t≤u+1) (hc : PKE.Correct b E)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3)
    (ε : ℝ) (hε : 0≤ε) (tests : ∀ j<A.time,bounded p b S E D l ε (bitProgram p A) j) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      A.time*((((u+1)*(p.n+1)^u : ℕ):ℝ)*(2*p.n*ε)) :=
  ThresholdGapExposureBound.raw p b S E D l u hc width leg priv A ε hε tests
    (fun j _ => ThresholdGapExposureBound.all_reachable p u ht _ j)

private theorem square (k : ℕ) : (k+6)^2≤2^(k+6) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+6=k+6+1 by omega,pow_succ 2 (k+6)]
    exact (show (k+6+1)^2≤(k+6)^2*2 by nlinarith [Nat.zero_le (k*k)]).trans (Nat.mul_le_mul_right 2 ih)

theorem barrier (C e : ℕ) : ∃ n,C*(n+1)^e<ThresholdGapRosterLoss.number n n 0 := by
  let k := C+e+6
  let n := 2^k
  have room : C+(k+1)*e+1≤n := by
    have h := square (C+e)
    dsimp [n,k];nlinarith
  have hc : C≤2^C := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hn : n+1≤2^(k+1) := by
    rw [pow_succ];dsimp [n]
    have : 0<2^k := by positivity
    omega
  have one : C*(n+1)^e≤2^(C+(k+1)*e) := by
    rw [pow_add,pow_mul];exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hn e)
  have huge := Nat.pow_le_pow_right (by decide : 0<2) room
  rw [pow_succ] at huge
  have pos : 1<2^(C+(k+1)*e) ∨ C=0 := by
    by_cases z : C=0
    · exact Or.inr z
    · exact Or.inl (Nat.one_lt_pow (by omega) (by decide))
  refine ⟨n,?_⟩
  have full := ThresholdGapRosterLoss.full_threshold_count n
  rcases pos with a|rfl
  · omega
  · simp only [zero_mul]
    have : 1<2^n := Nat.one_lt_pow (by dsimp [n];positivity) (by decide)
    omega
end Foundations.ThresholdGapRosterBarrier
