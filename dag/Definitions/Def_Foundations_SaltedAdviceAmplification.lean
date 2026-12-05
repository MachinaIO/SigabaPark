import Definitions.Def_Foundations_SaltedPreprocessingROM
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Removing preprocessing advice in multi-challenge inversion
For each fixed oracle and advice, run the online inverter on independent fresh
password/salt pairs with independent online coins. Jensen's inequality and advice
enumeration turn any bound on these simultaneous successes without preprocessing
into a bound in Definition 18.3. Sharing the sampled oracle across challenges is
essential. -/
namespace Foundations.SaltedAdviceAmplification
open Cslib Cslib.Probability.PMF SaltedPreprocessingROM
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

noncomputable def trial (H : D × S → Y) (onl : Y → S → Online D S Y) : PMF Bool :=
  (uniformOfFintype (D × S)).bind fun z =>
    (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (H q)))
      (onl (H z) z.2)).map fun w => decide (H (w,z.2)=H z)

noncomputable def repeatTrial (μ : PMF Bool) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | n+1 => μ.bind fun yes => if yes then repeatTrial μ n else PMF.pure false

theorem repeat_prob (μ : PMF Bool) (k : ℕ) :
    ((repeatTrial μ k) true).toReal = (μ true).toReal^k := by
  induction k with
  | zero => simp [repeatTrial]
  | succ k ih =>
    rw [repeatTrial,bind_apply_toReal,Fintype.sum_bool]
    simp [ih,pow_succ,mul_comm]

noncomputable def simultaneous (k : ℕ) (onl : Y → S → Online D S Y) : PMF Bool :=
  (uniformOfFintype (D × S → Y)).bind fun H => repeatTrial (trial H onl) k

private theorem jensen {A : Type} [Fintype A] (μ : PMF A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    (∑ a, (μ a).toReal*f a)^k ≤ ∑ a, (μ a).toReal*(f a)^k :=
  Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _ (fun _ _ => ENNReal.toReal_nonneg)
    (sum_toReal μ) (fun i _ => hf i) k

theorem moment (ell k : ℕ) (off : (D × S → Y) → PMF (Fin ell → Bool))
    (onl : (Fin ell → Bool) → Y → S → Online D S Y) :
    ((game ell off onl) true).toReal^k ≤ ∑ l, ((simultaneous k (onl l)) true).toReal := by
  let U := uniformOfFintype (D × S → Y)
  let p := fun H l => (trial H (onl l) true).toReal
  change ((U.bind fun H => (off H).bind fun l => trial H (onl l)) true).toReal^k ≤ _
  simp only [bind_apply_toReal]
  apply (jensen U _ (fun H => Finset.sum_nonneg fun l _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) k).trans
  calc
    _ ≤ ∑ H, (U H).toReal * ∑ l, (off H l).toReal * (p H l)^k := by
      apply Finset.sum_le_sum
      intro H _
      exact mul_le_mul_of_nonneg_left (jensen (off H) (p H) (fun _ => ENNReal.toReal_nonneg) k) ENNReal.toReal_nonneg
    _ ≤ ∑ H, (U H).toReal * ∑ l, (p H l)^k := by
      gcongr with H _ l _
      exact mul_le_of_le_one_left (pow_nonneg ENNReal.toReal_nonneg _) (by
        simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) ((off H).coe_le_one l))
    _ = _ := by
      simp only [Finset.mul_sum,simultaneous,bind_apply_toReal,repeat_prob]
      exact Finset.sum_comm

theorem remove_advice (ell k : ℕ) (hk : 0<k) (he : ell≤k)
    (off : (D × S → Y) → PMF (Fin ell → Bool))
    (onl : (Fin ell → Bool) → Y → S → Online D S Y) (b : ℝ) (hb : 0≤b)
    (hc : ∀ l, ((simultaneous k (onl l)) true).toReal ≤ b^k) :
    ((game ell off onl) true).toReal ≤ 2*b := by
  apply le_of_not_gt
  intro h
  have lo := pow_lt_pow_left₀ h (by positivity) (Nat.ne_of_gt hk)
  have hi := (moment ell k off onl).trans (Finset.sum_le_sum (fun l _ => hc l))
  have two : (2:ℝ)^ell ≤ 2^k := pow_le_pow_right₀ (by norm_num) he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hi
  rw [mul_pow] at lo
  exact (not_lt_of_ge (hi.trans (mul_le_mul_of_nonneg_right two (pow_nonneg hb k)))) lo

end Foundations.SaltedAdviceAmplification
