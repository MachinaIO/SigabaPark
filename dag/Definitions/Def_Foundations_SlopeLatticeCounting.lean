import Definitions.Def_Foundations_Game
import Mathlib.Data.ZMod.Basic

/-! Counting slopes for Boneh–Shoup Lemma 3.7 without a primality assumption.
Orient a short difference so its horizontal coordinate s is positive. The
integer lines a*s = q*k+y are periodic in k modulo s. For each of these s
choices, the possible integral slopes lie in an interval of length 2B/s. -/
namespace Foundations.SlopeLattice

def strip (q B s : ℕ) [NeZero q] : Finset (ZMod q) :=
  ((Finset.range s) ×ˢ (Finset.range (2*B/s+2))).image fun ij =>
    ((((q:ℤ)*ij.1-B)/(s:ℤ) + ij.2 : ℤ) : ZMod q)

theorem strip_card (q B s : ℕ) [NeZero q] (hs : s ≤ B) :
    (strip q B s).card ≤ 4*B := by
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_product,Finset.card_range,Nat.mul_add]
  have h := Nat.div_mul_le_self (2*B) s
  rw [Nat.mul_comm s (2*B/s)]
  omega

theorem mem_strip {q B s : ℕ} [NeZero q] (hs : 0 < s) (a : ZMod q)
    (y : ℤ) (hy : |y| < (B:ℤ)) (he : (y : ZMod q) = a*s) :
    a ∈ strip q B s := by
  have hsz : (0:ℤ)<s := by exact_mod_cast hs
  have hv : (((a.val:ℤ)*s-y : ℤ) : ZMod q) = 0 := by push_cast; simp [he]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
  let i := k % (s:ℤ)
  let x := (a.val:ℤ) - (q:ℤ)*(k/s)
  have hi := Int.emod_nonneg k hsz.ne'
  have hil := Int.emod_lt_of_pos k hsz
  have hx : x*s = (q:ℤ)*i + y := by
    have e := congrArg (fun t : ℤ => (q:ℤ)*t) (Int.emod_add_mul_ediv k s)
    dsimp [x,i]; nlinarith
  let base := ((q:ℤ)*i-B)/(s:ℤ)
  let j := x-base
  have hbase := Int.ediv_mul_le ((q:ℤ)*i-B) hsz.ne'
  have hnext := Int.lt_ediv_add_one_mul_self ((q:ℤ)*i-B) hsz
  rw [abs_lt] at hy
  have hj : 0 ≤ j := by
    have e : base < x := (Int.ediv_lt_iff_lt_mul hsz).2 (by linarith [hx])
    dsimp [j]; omega
  have hj' : j-1 ≤ (2*(B:ℤ))/(s:ℤ) := by
    apply (Int.le_ediv_iff_mul_le hsz).2
    dsimp [j,base]; nlinarith
  refine Finset.mem_image.mpr ⟨(i.toNat,j.toNat),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · simp only [Finset.mem_range]; dsimp [i]; omega
  · simp only [Finset.mem_range]
    have hc : ((2*B/s : ℕ):ℤ) = (2*(B:ℤ))/(s:ℤ) := by push_cast; rfl
    omega
  · change (((((q:ℤ)*(i.toNat:ℤ)-B)/(s:ℤ) + (j.toNat:ℤ)) : ℤ) : ZMod q) = a
    rw [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]
    change ((base+j : ℤ) : ZMod q) = a
    rw [show base+j=x by dsimp [j]; ring]
    simp [x]

end Foundations.SlopeLattice
