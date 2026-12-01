import Definitions.Def_Foundations_SaltedProduct

/-! # Salted inversion with many challenges sharing one random table
Every trial samples a fresh private plan and a fresh challenge. Conditioned on the
revealed history, its success probability depends on the cache size divided by the
salt-space size. Multiplication across successful trials gives the direct-product bound. -/
namespace Foundations.SaltedTrace
open Cslib Cslib.Probability.PMF SaltedAdviceAmplification
open scoped ENNReal
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

abbrev Plans (D S Y : Type) := Y → S → Plan D S Y

noncomputable def perTrial (D S Y : Type) [Fintype D] [Fintype S] [Fintype Y] (T k : ℕ) : ℝ :=
  ((k*(T+1):ℕ)/(Fintype.card S:ℝ)+T)*((Fintype.card D:ℝ)⁻¹+(Fintype.card Y:ℝ)⁻¹)

noncomputable def mixed (P : PMF (Plans D S Y)) (T : ℕ) (H : D × S → Y) :=
  P.bind fun next => visible next T H

private theorem gate {C : Type} (μ : PMF (Bool × C)) (f : (Bool × C) → PMF Bool) (b : ℝ≥0∞)
    (hf : ∀ z ∈ μ.support, z.1=true → f z true ≤ b) :
    (μ.bind (fun z => if z.1 then f z else PMF.pure false)) true ≤ ((μ.map Prod.fst) true)*b := by
  classical
  rw [PMF.bind_apply,PMF.map_apply,← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  rintro ⟨v,c⟩
  cases v
  · simp
  · by_cases h : (true,c)∈μ.support
    · simpa using mul_le_mul_of_nonneg_left (hf _ h rfl) (by positivity : 0 ≤ μ (true,c))
    · simp [(PMF.apply_eq_zero_iff ..).mpr h]

theorem direct_product (P : PMF (Plans D S Y)) (T k : ℕ) :
    (((uniformOfFintype (D × S → Y)).bind fun H => repeatTrial (mixed P T H) k) true).toReal ≤
      (perTrial D S Y T k)^k := by
  let b := perTrial D S Y T k
  have pos : 0≤b := by dsimp [b,perTrial]; positivity
  let U := ENNReal.ofReal b
  have recBound (j : ℕ) (c : Cache D S Y) (size : c.length+j*(T+1)≤k*(T+1)) :
      ((table c).bind fun H => repeatTrial (mixed P T H) j) true ≤ U^j := by
    induction j generalizing c with
    | zero => simp [repeatTrial,PMF.bind_const]
    | succ j ih =>
      let cont := fun (v : Bool) (H : D × S → Y) => if v then repeatTrial (mixed P T H) j else PMF.pure false
      change ((table c).bind fun H => (mixed P T H).bind fun v => cont v H) true ≤ _
      simp only [mixed,PMF.bind_bind]
      rw [PMF.bind_comm (table c) P]
      apply bind_apply_le_on_support
      intro next _
      change ((table c).bind fun H => (visible next T H).bind fun v => cont v H) true ≤ _
      rw [step_complete]
      let f := fun z : Bool × Cache D S Y => (table z.2).bind fun H => repeatTrial (mixed P T H) j
      have eq (z : Bool × Cache D S Y) :
          (table z.2).bind (cont z.1) = if z.1 then f z else PMF.pure false := by
        cases z with | mk v c => cases v <;> simp [cont,f,PMF.bind_const]
      simp only [eq]
      apply (gate _ f _ (fun z hz _ => ih z.2 (by rw [size_step next T c z hz];rw [Nat.succ_mul] at size;omega))).trans
      rw [pow_succ']
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) pos).mpr
      apply (step_bound next T c).trans
      dsimp [b,perTrial]
      gcongr
      omega
  have empty : table ([] : Cache D S Y) = uniformOfFintype (D × S → Y) := by
    simp [table,RandomOracle.ofList_nil,RandomOracle.complete_empty,pi_uniformOfFintype]
  rw [← empty]
  have h := recBound k [] (by simp)
  have conv := ENNReal.toReal_mono (show U^k≠⊤ by dsimp [U];finiteness) h
  simpa only [U,ENNReal.toReal_pow,ENNReal.toReal_ofReal pos] using conv

end Foundations.SaltedTrace
