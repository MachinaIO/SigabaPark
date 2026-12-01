import Definitions.Def_Foundations_SAEPEuclideanClock

/-! # Unsigned normalization and lifting for short RSA solutions
The next slope and intercept are canonical nonnegative residues. The
return step is an ordinary unsigned ceiling division. These identities
allow the tape evaluator to use unsigned arithmetic throughout. -/
namespace Foundations.SAEPNaturalDescent
open SAEPEuclideanStep SAEPShortSolver

def negMod (n a : ℕ) := (n-a%n)%n
def diffMod (n a b : ℕ) := (a%n+negMod n b)%n
def ceilLift (n s c j : ℕ) := (n*(j+1)-c+(s-1))/s

theorem negMod_law (n a : ℕ) (hn : 0<n) :
    (negMod n a : ℤ)=(-(a:ℤ))%(n:ℤ) := by
  unfold negMod
  rw [Int.natCast_mod,Int.ofNat_sub (Nat.mod_lt _ hn).le,Int.natCast_mod]
  rw [Int.sub_emod,Int.emod_self,zero_sub,Int.emod_emod]
  exact Int.neg_modEq_neg.mpr (Int.emod_emod ..)

theorem diffMod_law (n a b : ℕ) (hn : 0<n) :
    (diffMod n a b : ℤ)=((a:ℤ)-b)%(n:ℤ) := by
  simp only [diffMod,Int.natCast_mod,Int.natCast_add,negMod_law n b hn]
  rw [Int.add_emod_emod,Int.emod_add_emod,sub_eq_add_neg]

theorem lift_law (n s c j : ℕ) (hs : 0<s) (hc : c<n) :
    lift n s c j = (ceilLift n s c j : ℤ) := by
  have le : c≤n*(j+1) := hc.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let u : ℤ := n*(j+1)-c
  have pos : 0<(s:ℤ) := by exact_mod_cast hs
  have h := Int.emod_add_ediv_mul (-u) (s:ℤ)
  have modpos := Int.emod_nonneg (-u) pos.ne'
  have modlt := Int.emod_lt_of_pos (-u) pos
  have eq : (u+(-u)%s)/s = -((-u)/s) := by
    rw [show u+(-u)%s=(-((-u)/s))*(s:ℤ) by linarith,Int.mul_ediv_cancel _ pos.ne']
  have ceil : (u+(s-1:ℤ))/s = -((-u)/s) := by
    apply le_antisymm
    · rw [Int.le_iff_lt_add_one,Int.ediv_lt_iff_lt_mul pos];nlinarith
    · rw [Int.le_ediv_iff_mul_le pos];nlinarith
  unfold lift ceilLift
  rw [Int.natCast_div,Int.natCast_add,Int.ofNat_sub le,Int.ofNat_sub (show 1≤s from hs)]
  simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int,Int.natCast_one]
  change ((n:ℤ)*(j+1)+(c-(n:ℤ)*(j+1))%s-c)/s=_
  rw [show (c:ℤ)-n*(j+1)= -u by dsimp [u];ring,
    show (n:ℤ)*(j+1)+(-u)%s-c=u+(-u)%s by dsimp [u];ring,eq]
  exact ceil.symm

theorem solve_mod (fuel : ℕ) (n a b k w : ℤ) :
    solve fuel n (a%n) (b%n) k w = solve fuel n a b k w := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have same : (a%n*k+b%n)%n=(a*k+b)%n :=
      Int.ModEq.add (Int.ModEq.mul_right k (Int.emod_emod ..)) (Int.emod_emod ..)
    simp only [solve,slope,offset,index,Int.emod_emod,same] <;> rfl

theorem next (fuel n s c k w : ℕ) (hs : 0<s) :
    solve fuel s (negMod s n) (diffMod s c n) ((k:ℤ)-1) w =
      solve fuel s (-(n:ℤ)) ((c:ℤ)-n) ((k:ℤ)-1) w := by
  rw [negMod_law s n hs,diffMod_law s c n hs,solve_mod]
end Foundations.SAEPNaturalDescent
