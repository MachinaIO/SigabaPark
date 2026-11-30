import Definitions.Def_Foundations_CHKSlots

/-! # Averaging over the embedded one-time key in multi-challenge CCA -/
namespace Foundations.CHKTranscript
variable {I C S M K R : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]
variable [Fintype R] [Nonempty R] (setup : R → Setup I C S M K) (adv : R → Multi I C S M) (dummy : M)
def bit (b : Bool) : ℝ := if b then 1 else 0
def observed (r : R) (j : ℕ) := bit (hybrid (setup r) (adv r) 0 j [])
noncomputable def acceptRate (j : ℕ) := (∑ r, observed setup adv r j)/(Fintype.card R : ℝ)

def draw (Q : ℕ) (z : R × Fin Q) := embedded (setup z.1) dummy (adv z.1) 0 z.2.val []

private theorem tel (f : ℕ → ℝ) (Q : ℕ) : (∑ i : Fin Q, (f (i.val+1)-f i.val)) = f Q - f 0 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    ring

theorem sum_wins (Q : ℕ) (r : R) :
    (∑ j : Fin Q, ∑ b : Bool, won (draw setup adv dummy Q (r,j)) b false) =
      Q + observed setup adv r Q - observed setup adv r 0 := by
  have row (j : Fin Q) :
      (∑ b : Bool, won (draw setup adv dummy Q (r,j)) b false) =
      1+(observed setup adv r (j.val+1)-observed setup adv r j.val) := by
    simp only [Fintype.sum_bool,won,draw,pre_law,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,observed,bit]
    have bits (x y : Bool) : ((if x = true then (1:ℝ) else 0) + (if y = false then 1 else 0)) =
        1+((if x = true then 1 else 0)-(if y = true then 1 else 0)) := by
      cases x <;> cases y <;> norm_num
    exact bits _ _
  simp_rw [row]
  rw [Finset.sum_add_distrib,tel]; simp; ring

theorem many (Q : ℕ) (hQ : 0<Q) :
    letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
    |acceptRate setup adv Q-acceptRate setup adv 0| / 2 ≤
      Q*|success (draw setup adv dummy Q) true-1/2| + Q*otsSuccess (draw setup adv dummy Q) := by
  letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  have hk := cca (draw setup adv dummy Q)
  have denom : (Fintype.card R : ℝ) ≠ 0 := by positivity
  have nq : (Q:ℝ) ≠ 0 := by positivity
  have hs : (Q:ℝ)*(success (draw setup adv dummy Q) false-1/2) =
      (acceptRate setup adv Q-acceptRate setup adv 0)/2 := by
    simp only [success,Fintype.sum_prod_type,sum_wins,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,acceptRate]
    field_simp; ring
  have hz := congrArg abs hs
  rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0≤(Q:ℝ)),abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
  rw [←hz,←mul_add]
  exact mul_le_mul_of_nonneg_left hk (by positivity)
end Foundations.CHKTranscript
