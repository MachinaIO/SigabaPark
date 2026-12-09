import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-! # The planting probability and unblinding step of repeated RSA inversion

Boneh–Shoup, Lemma 13.6, pp. 541–543. A marked slot has mask digit zero.
The reveal transcript fixes unmarked digits at the revealed positions and a
marked digit at the fresh output. Duplicate reveals require only one digit.
The algebra below treats the unit branch of RSA. -/
namespace Foundations.RSARevealMask

/-- On a marked slot, division by the blinder maps a valid root of the
presented image to a root of the original challenge. -/
theorem unblind {G : Type*} [CommGroup G] (e : ℕ) (challenge z x : G)
    (hx : x^e = z^e*challenge) : (x/z)^e = challenge := by
  rw [div_pow,hx]
  simp

/-- Blinding followed by multiplication by a unit is a permutation when the
power map is a permutation. Restricting its outputs to the accepted range
therefore gives a bijection on the accepted samples. -/
def blinded {G : Type*} [CommGroup G] (power : G ≃ G) (challenge : G) :
    G ≃ G := power.trans (Equiv.mulRight challenge)

def accepted {G : Type*} [CommGroup G] (power : G ≃ G) (challenge : G) (Y : Set G) :
    {x // blinded power challenge x ∈ Y} ≃ Y where
  toFun x := ⟨blinded power challenge x.1,x.2⟩
  invFun y := ⟨(blinded power challenge).symm y.1,by simp [y.2]⟩
  left_inv := by intro x; ext; simp
  right_inv := by intro x; ext; simp

/-- For a fixed transcript with `r` distinct reveals, the relevant digits
consist of one distinguished output digit and `r` reveal digits. -/
def goodDigits (Q r : ℕ) :=
  {z : Fin (Q+1) × (Fin r → Fin (Q+1)) // z.1 = 0 ∧ ∀ i, z.2 i ≠ 0}

def digitsEquiv (Q r : ℕ) : goodDigits Q r ≃ (Fin r → Fin Q) where
  toFun z i := (z.1.2 i).pred (z.2.2 i)
  invFun f := ⟨(0,fun i => (f i).succ),rfl,fun i => Fin.succ_ne_zero _⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact z.2.1.symm
    · funext i; exact Fin.succ_pred _ (z.2.2 i)
  right_inv f := by funext i; apply Fin.ext; simp

theorem favorable (Q r : ℕ) : Nat.card (goodDigits Q r) = Q^r := by
  rw [Nat.card_congr (digitsEquiv Q r),Nat.card_eq_fintype_card]
  simp

theorem probability (Q r : ℕ) (hr : r ≤ Q) :
    1 ≤ (2.72 : ℝ) * (Q+1) *
      ((Q : ℝ)^r / ((Q+1) * (Q+1)^r)) := by
  by_cases hz : Q = 0
  · have : r = 0 := by omega
    subst Q; subst r; norm_num
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hb : (1 : ℝ) ≤ 1+1/Q := by linarith [one_div_pos.mpr hQ]
  have h₁ : (1 + 1/(Q:ℝ))^Q ≤ Real.exp 1 := by
    calc _ ≤ (Real.exp (1/(Q:ℝ)))^Q := by
            apply pow_le_pow_left₀ (by positivity)
            linarith [Real.add_one_le_exp (1/(Q:ℝ))]
         _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h₂ := (pow_le_pow_right₀ hb hr).trans h₁
  have h₃ : (1 + 1/(Q:ℝ))^r ≤ 2.72 := h₂.trans (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have he : (1 + 1/(Q:ℝ)) = (Q+1)/Q := by field_simp
  rw [he,div_pow] at h₃
  have hp := (div_le_iff₀ (pow_pos hQ r)).mp h₃
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  calc 1 * (((Q:ℝ)+1)*((Q:ℝ)+1)^r) = (Q+1)*((Q:ℝ)+1)^r := one_mul _
       _ ≤ (Q+1)*(2.72*Q^r) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

end Foundations.RSARevealMask
