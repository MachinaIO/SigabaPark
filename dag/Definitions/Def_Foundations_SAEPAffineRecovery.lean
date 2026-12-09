import Definitions.Def_Foundations_SAEPPlusRSA
/-! # Recovering RSA-SAEP+ preimages from two low-order blocks
After multiplicative randomization, the two unobserved high blocks obey
an affine congruence. A second solution would determine the multiplier
from a nonzero difference of short blocks. For a unit difference there
is just one such multiplier per difference pair. Counting differences
uses a square in the number of possible high blocks. -/
namespace Foundations.SAEPAffineRecovery
open Cslib
variable (N : ℕ) [NeZero N]

def differences (B : ℕ) : Finset ℤ := Finset.Icc (1-(B:ℤ)) ((B:ℤ)-1)
def exceptional (B : ℕ) : Finset (ZMod N) :=
  ((differences B ×ˢ differences B).filter (fun ij => ij.1≠0)).image
    (fun ij => (ij.2 : ZMod N)*(ij.1 : ZMod N)⁻¹)

theorem card_le (B : ℕ) : (exceptional N B).card≤(2*B-1)^2 := by
  unfold exceptional
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le ..).trans
  rw [Finset.card_product,pow_two]
  have h : (differences B).card=2*B-1 := by simp [differences,Int.card_Icc];omega
  rw [h]

theorem short_diff (B : ℕ) (a b : Fin B) : (a.val:ℤ)-b.val∈differences B := by
  simp [differences];omega

theorem unique (B : ℕ) (a b : ZMod N) (good : a∉exceptional N B)
    (unit : ∀ j∈differences B,j≠0 → IsUnit (j : ZMod N))
    (u v u' v' : Fin B)
    (one : (v.val : ZMod N)=a*(u.val : ZMod N)+b)
    (two : (v'.val : ZMod N)=a*(u'.val : ZMod N)+b) : u=u' := by
  by_contra ne
  let j : ℤ := (u.val:ℤ)-u'.val
  let l : ℤ := (v.val:ℤ)-v'.val
  have hj : j∈differences B := short_diff B u u'
  have hl : l∈differences B := short_diff B v v'
  have nz : j≠0 := by intro z;apply ne;apply Fin.ext;dsimp [j] at z;omega
  have h : (l:ZMod N)=a*(j:ZMod N) := by simp [j,l,one,two,mul_sub]
  apply good
  apply Finset.mem_image.mpr
  refine ⟨(j,l),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hl⟩,nz⟩,?_⟩
  change (l:ZMod N)*(j:ZMod N)⁻¹=a
  rw [h,mul_assoc,ZMod.mul_inv_of_unit _ (unit j hj nz),mul_one]

theorem affine (k : ℕ) (a r s u v : ZMod N) (powUnit : IsUnit ((2:ZMod N)^k))
    (relation : s+2^k*v=a*(r+2^k*u)) :
    v=a*u+(a*r-s)*((2:ZMod N)^k)⁻¹ := by
  have eq : a*r-s=2^k*v-a*u*2^k := by linear_combination -relation
  rw [eq,←mul_comm v,←sub_mul,mul_assoc,ZMod.mul_inv_of_unit _ powUnit,mul_one]
  ring

theorem probability (B : ℕ) :
    ((Probability.PMF.uniformOfFintype (ZMod N)).toOuterMeasure
      (exceptional N B : Set (ZMod N))).toReal ≤ ((2*B-1 : ℕ):ℝ)^2/N := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Finset.mem_coe,Finset.filter_mem_eq_inter,Finset.univ_inter,ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast card_le N B

theorem rsa_unit {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (bp : B≤p) (bq : B≤q)
    (j : ℤ) (hj : j∈differences B) (nz : j≠0) : IsUnit (j : ZMod (p*q)) := by
  have range := Finset.mem_Icc.mp hj
  have pos : 0<j.natAbs := Int.natAbs_pos.mpr nz
  have small : j.natAbs<B := by omega
  have h (r : ℕ) (prime : r.Prime) (bound : B≤r) : r.Coprime j.natAbs :=
    prime.coprime_iff_not_dvd.mpr fun dv => (by omega : j.natAbs<r).not_ge (Nat.le_of_dvd pos dv)
  have both : (p*q).Coprime j.natAbs := Nat.coprime_mul_iff_left.mpr ⟨h p hp bp,h q hq bq⟩
  rw [ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_gcd_eq_one]
  exact both.gcd_eq_one

end Foundations.SAEPAffineRecovery
