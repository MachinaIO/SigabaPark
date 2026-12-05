import Definitions.Def_Foundations_SaltedDirectProduct
import Definitions.Def_Foundations_SaltedPlan

/-! # Positive-query salted inversion with unrestricted preprocessing
Boneh–Shoup Theorem 18.2, for Q ≥ 1. The constant 20 is independent of the
advice length, query count, dictionary, salt set and range. Verification costs
one additional probe in the proof, and the online inverter may return any
colliding preimage at the given salt. -/
namespace Foundations.SaltedPositiveROM
open Cslib Cslib.Probability.PMF SaltedAdviceAmplification SaltedPreprocessingROM
open SaltedTrace (cover direct_product mixed perTrial plans)
variable {D S Y : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

theorem multi (k Q : ℕ) (P : Y → S → Online D S Y)
    (budget : ∀ y s, (P y s).IsQueryBounded Q) :
    (simultaneous k P true).toReal ≤ (perTrial D S Y (Q+1) k)^k := by
  apply le_trans _ (direct_product (plans P) (Q+1) k)
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  apply bind_apply_mono_on_support
  intro H _
  apply (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [repeat_prob,repeat_prob]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cover P Q budget H)

theorem positive (ell Q : ℕ) (hq : 1≤Q) (range : Fintype.card D ≤ Fintype.card Y)
    (off : (D × S → Y) → PMF (Fin ell → Bool)) (onl : (Fin ell → Bool) → Y → S → Online D S Y)
    (budget : ∀ l y s, (onl l y s).IsQueryBounded Q) :
    ((game ell off onl) true).toReal ≤
      20*((ell:ℝ)*Q/(Fintype.card S*Fintype.card D : ℝ)+Q/(Fintype.card D : ℝ)) := by
  have bound := remove_advice ell (ell+1) (by omega) (by omega) off onl
    (perTrial D S Y (Q+1) (ell+1)) (by unfold perTrial; positivity)
    (fun l => multi (ell+1) Q (onl l) (budget l))
  apply bound.trans
  have hd : 0<(Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 1≤(Fintype.card S:ℝ) := by exact_mod_cast Fintype.card_pos
  have hy : (Fintype.card Y:ℝ)⁻¹ ≤ (Fintype.card D:ℝ)⁻¹ :=
    inv_anti₀ hd (by exact_mod_cast range)
  have hQ : 1≤(Q:ℝ) := by exact_mod_cast hq
  unfold perTrial
  push_cast
  calc
    _ ≤ 2*(((ell:ℝ)+1)*(3*Q)/(Fintype.card S:ℝ)+2*Q)*
        ((Fintype.card D:ℝ)⁻¹+(Fintype.card D:ℝ)⁻¹) := by
          rw [mul_assoc]; gcongr <;> linarith
    _ ≤ _ := by
      have hsp : 0<(Fintype.card S:ℝ) := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ)≤Q),
        (by positivity : (0:ℝ) ≤ ell*Q)]

end Foundations.SaltedPositiveROM
