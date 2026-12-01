import Definitions.Def_Foundations_SAEPAffineRecovery
/-! # Euclidean elimination for the short affine RSA congruence
For each wrap of the affine progression, its least residue is attained
at the first index after the wrap. The smaller problem searches these
residues modulo the slope. Witnesses lift by one exact division. -/
namespace Foundations.SAEPEuclideanStep

def Hit (n a b k w x : ℤ) := 0≤x ∧ x≤k ∧ (a*x+b)%n<w
def wraps (n a b k : ℤ) := (a*k+b)/n
def lift (n a b j : ℤ) := (n*(j+1)+(b-n*(j+1))%a-b)/a

theorem down {n a b k w x : ℤ} (hn : 0<n) (ha : 0<a) (hb : 0≤b) (miss : w≤b)
    (h : Hit n a b k w x) :
    ∃ j,Hit a (-n) (b-n) (wraps n a b k-1) w j := by
  obtain ⟨hx,hk,hw⟩ := h
  let t := (a*x+b)/n
  have nonneg : 0≤a*x+b := by positivity
  have ht : 0≤t := Int.ediv_nonneg nonneg hn.le
  have decomp : (a*x+b)%n+t*n=a*x+b := Int.emod_add_ediv_mul .. 
  have tpos : 0<t := by
    by_contra! nope
    have tz : t=0 := by omega
    rw [tz,zero_mul] at decomp
    nlinarith [mul_nonneg ha.le hx]
  have upper : t≤wraps n a b k :=
    Int.ediv_le_ediv hn (by nlinarith [mul_le_mul_of_nonneg_left hk ha.le])
  refine ⟨t-1,by omega,by omega,?_⟩
  have eq : -n*(t-1)+(b-n)=(a*x+b)%n-x*a := by nlinarith [decomp]
  have rpos := Int.emod_nonneg (a*x+b) hn.ne'
  rw [eq,Int.sub_mul_emod_self_right]
  have dd := Int.emod_add_ediv_mul ((a*x+b)%n) a
  have pos := mul_nonneg (Int.ediv_nonneg rpos ha.le) ha.le
  omega

theorem up {n a b k w j : ℤ} (hn : 0<n) (ha : 0<a) (small : a≤n)
    (hb : b<n) (h : Hit a (-n) (b-n) (wraps n a b k-1) w j) :
    Hit n a b k w (lift n a b j) := by
  obtain ⟨hj,hk,hw⟩ := h
  let d := b-n*(j+1)
  let y := d%a
  have formula : -n*j+(b-n)=d := by dsimp [d]; ring
  rw [formula] at hw
  have decomp : y+d/a*a=d := Int.emod_add_ediv_mul .. 
  have hy : 0≤y := Int.emod_nonneg _ ha.ne'
  have hya : y<a := Int.emod_lt_of_pos _ ha
  have hmultiple : n*(j+1)+y-b=(-(d/a))*a := by dsimp [d] at decomp ⊢; linarith
  have hl : lift n a b j= -(d/a) := by
    unfold lift;change (n*(j+1)+y-b)/a=_
    rw [hmultiple,Int.mul_ediv_cancel _ ha.ne']
  have hprod : a*(lift n a b j)+b=(j+1)*n+y := by rw [hl];nlinarith [hmultiple]
  have jw : (j+1)*n≤a*k+b :=
    (Int.le_ediv_iff_mul_le hn).mp (by change j≤(a*k+b)/n-1 at hk;omega)
  have nonneg : 0≤lift n a b j := by
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hneg.le,mul_nonneg hj hn.le]
  have le : lift n a b j≤k := by
    by_contra! hlarge
    nlinarith [mul_le_mul_of_nonneg_left (show k+1≤lift n a b j by omega) ha.le]
  refine ⟨nonneg,le,?_⟩
  rw [hprod,Int.mul_add_emod_self_right,Int.emod_eq_of_lt hy (lt_of_lt_of_le hya small)]
  exact hw
end Foundations.SAEPEuclideanStep
