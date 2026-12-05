import Definitions.Def_Foundations_ThresholdElGamalFull

/-! Public coefficient commitments in Feldman VSS (§22.4). Each dealer
commits to all coefficients of its polynomial. A recipient verifies its own
evaluation using the public transcript; summing dealer shares evaluates the
sum polynomial. -/
namespace Foundations.ThresholdFeldmanSharing
open Foundations.ThresholdElGamalFull
variable {q k : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]

def share (c : Fin k → ZMod q) (x : ZMod q) := ∑ j, c j*x^j.val

def commit (g : G) (c : Fin k → ZMod q) (j : Fin k) := power g (c j)

def expected (C : Fin k → G) (x : ZMod q) := ∏ j, C j ^ (x^j.val).val

theorem expected_commit (g : G) (hg : g^q=1) (c : Fin k → ZMod q) (x : ZMod q) :
    expected (commit g c) x = power g (share c x) := by
  let n := ∑ j, (c j).val*(x^j.val).val
  have hn : (n : ZMod q) = share c x := by simp [n,share]
  have hm : g^(n%q)=g^n := by
    conv_rhs => rw [← Nat.mod_add_div n q,pow_add,pow_mul,hg,one_pow,mul_one]
  simp only [expected,commit,power,← pow_mul,Finset.prod_pow_eq_pow_sum]
  change g^n=g^(share c x).val
  rw [← hn,ZMod.val_natCast,hm]

theorem accepts_iff (g : G) (hg : g^q=1) (hi : Function.Injective (power (q := q) g))
    (c : Fin k → ZMod q) (x y : ZMod q) : power g y = expected (commit g c) x ↔ y=share c x := by
  rw [expected_commit g hg]
  exact hi.eq_iff

theorem sum_dealers {ι : Type} [Fintype ι] (c : ι → Fin k → ZMod q) (x : ZMod q) :
    (∑ i, share (c i) x) = share (∑ i, c i) x := by
  simp only [share,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

end Foundations.ThresholdFeldmanSharing
