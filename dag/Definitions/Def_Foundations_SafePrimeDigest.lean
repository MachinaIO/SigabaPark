import Definitions.Def_Foundations_Impl_Schnorr
import Mathlib.FieldTheory.Finite.Basic

/-! # The signed-representative compression function (8.3)
A subgroup discrete-log challenge is converted to hash parameters by a fixed
exponentiation and a sign choice. Exponents of the hash inputs range from
one through q inclusive. -/
namespace Foundations.SafePrimeDigest
open Foundations.DLog Foundations.Schnorr
def repr {p : ℕ} (z : ZMod p) := if z.val ≤ p/2 then z else -z
theorem repr_sq {p : ℕ} (z : ZMod p) : repr z ^ 2 = z ^ 2 := by
  unfold repr; split <;> simp
def root (P : ZpParams) (u : ZMod P.p) := repr (u^((P.q+1)/2))
theorem root_sq (P : ZpParams) (odd : P.q % 2 = 1) (u : ZMod P.p) (hu : u^P.q = 1) :
    root P u ^ 2 = u := by
  rw [root,repr_sq,← pow_mul,show (P.q+1)/2*2 = P.q+1 by omega,pow_succ,hu,one_mul]

theorem in_range {p q : ℕ} [NeZero p] (safe : p = 2*q+1) (z : ZMod p) (hz : z ≠ 0) :
    1 ≤ (repr z).val ∧ (repr z).val ≤ q := by
  have hlt := z.val_lt
  have hn : 0 < z.val := Nat.pos_of_ne_zero (fun e => hz ((ZMod.val_eq_zero z).mp e))
  unfold repr; split
  · omega
  · rw [ZMod.neg_val,if_neg hz]; omega

theorem repr_neg {p : ℕ} [NeZero p] (z : ZMod p) : repr (-z) = repr z := by
  by_cases hz : z = 0
  · simp [hz]
  have hlt := z.val_lt
  by_cases he : z.val * 2 = p
  · have hn : -z = z := by
      apply ZMod.val_injective
      rw [ZMod.neg_val,if_neg hz]; omega
    rw [hn]
  · unfold repr
    rw [ZMod.neg_val,if_neg hz]
    split <;> split <;> first | rfl | exact neg_neg _ | (exfalso; omega)

abbrev Reps (P : ZpParams) := {x : ZMod P.p // 1 ≤ x.val ∧ x.val ≤ P.q}
abbrev Squares (P : ZpParams) := {u : ZMod P.p // u^P.q = 1}

/-- Explicit bijection for transporting uniform parameters in both directions. -/
def squareEquiv (P : ZpParams) (hv : P.Valid) (safe : P.p = 2*P.q+1)
    (odd : P.q%2 = 1) : Reps P ≃ Squares P := by
  letI := fact_p hv
  have sqmem (x : Reps P) : (x.val^2)^P.q = 1 := by
    have hx : x.val ≠ 0 := by
      intro e
      have h := x.property.1
      simp [e] at h
    rw [← pow_mul,show 2*P.q = P.p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx
  have rr (u : Squares P) : 1 ≤ (root P u.val).val ∧ (root P u.val).val ≤ P.q := by
    apply in_range safe
    apply pow_ne_zero
    intro e
    have h := u.property
    rw [e,zero_pow hv.2.1.ne_zero] at h
    exact zero_ne_one h
  refine ⟨fun x => ⟨x.val^2,sqmem x⟩,fun u => ⟨root P u.val,rr u⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    have hu : (root P (x.val^2))^2 = x.val^2 := root_sq P odd _ (sqmem x)
    have hr : repr x.val = x.val := by
      have := x.property.2
      simp [repr,show x.val.val ≤ P.p/2 by omega]
    have canon : repr (root P (x.val^2)) = root P (x.val^2) := by
      have hu : (root P (x.val^2)).val ≤ P.q := (rr ⟨x.val^2,sqmem x⟩).2
      simp only [repr,if_pos (show (root P (x.val^2)).val ≤ P.p / 2 by omega)]
    change root P (x.val^2) = x.val
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h
    · exact h
    · rw [← canon,h,repr_neg,hr]
  · intro u
    exact Subtype.ext (root_sq P odd _ u.property)

abbrev Msg (q : ℕ) := Fin q × Fin q
def digest {p q : ℕ} (x y : ZMod p) (a : Msg q) :=
  repr (x^(a.1.val+1)*y^(a.2.val+1))
def solve {q : ℕ} [Fact q.Prime] (a b : Msg q) : ZMod q :=
  ((a.1.val : ZMod q)-b.1.val)/((b.2.val : ZMod q)-a.2.val)

theorem extract {P : ZpParams} (hv : P.Valid) (odd : P.q % 2 = 1) (γ : ℕ)
    (a b : Msg P.q) (hne : a ≠ b)
    (hit : digest (root P (gen P)) (root P (gen P ^ γ)) a =
           digest (root P (gen P)) (root P (gen P ^ γ)) b) :
    letI := fact_q hv
    solve a b = (γ : ZMod P.q) := by
  letI := fact_q hv
  have hy : (gen P ^ γ)^P.q = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,gen_pow_q hv,one_pow]
  have sq := congrArg (fun z : ZMod P.p => z^2) hit
  simp only [digest,repr_sq,mul_pow] at sq
  have pow2 (z : ZMod P.p) (n : ℕ) : (z^n)^2 = (z^2)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp only [pow2 _ (a.1.val+1),pow2 _ (a.2.val+1),pow2 _ (b.1.val+1),pow2 _ (b.2.val+1),
    root_sq P odd _ (gen_pow_q hv),root_sq P odd _ hy,← pow_mul,← pow_add] at sq
  have eq := (gen_pow_eq_iff hv _ _).mp sq
  push_cast at eq
  have inj (i j : Fin P.q) (h : (i.val : ZMod P.q) = j.val) : i=j := by
    apply Fin.ext
    simpa [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h
  have den : (b.2.val : ZMod P.q)-a.2.val ≠ 0 := by
    intro he
    have hba := sub_eq_zero.mp he
    rw [hba] at eq
    have hf : (a.1.val : ZMod P.q) = b.1.val := by linear_combination eq
    exact hne (Prod.ext (inj _ _ hf) (inj _ _ hba.symm))
  change _ / _ = _
  apply (div_eq_iff den).mpr
  linear_combination eq
end Foundations.SafePrimeDigest
