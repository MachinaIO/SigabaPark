import Definitions.Def_Foundations_Game
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval

open Foundations

theorem solution (q r : ℕ) [Fact q.Prime] (hr : 2*r ≤ q) :
    ∃ bad : Finset (ZMod q), bad.card ≤ 16*r^2 ∧
      ∀ a ∉ bad, ∀ g : ℤ × ℤ,
        {u : ℤ × ℤ | (u.2 : ZMod q) = a*(u.1 : ZMod q) ∧
          |u.1-g.1| < (r:ℤ) ∧ |u.2-g.2| < (r:ℤ)}.Subsingleton := by
  classical
  let I := Finset.Ico (-(2*(r:ℤ))) (2*(r:ℤ))
  let bad := (I ×ˢ I).image (fun z : ℤ × ℤ => (z.2 : ZMod q)/(z.1 : ZMod q))
  have hcard : I.card = 4*r := by simp [I,Int.card_Ico]; omega
  refine ⟨bad, Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_product,hcard]; nlinarith
  · intro a ha g u hu v hv
    obtain ⟨hu,hux,huy⟩ := hu
    obtain ⟨hv,hvx,hvy⟩ := hv
    have xd : |u.1-v.1| < 2*(r:ℤ) := by
      rw [abs_lt] at hux hvx ⊢; omega
    have yd : |u.2-v.2| < 2*(r:ℤ) := by
      rw [abs_lt] at huy hvy ⊢; omega
    have rel : ((u.2-v.2 : ℤ) : ZMod q) = a*((u.1-v.1 : ℤ) : ZMod q) := by
      push_cast; rw [hu,hv,mul_sub]
    have small (d : ℤ) (hd : |d| < 2*(r:ℤ)) (hz : (d : ZMod q) = 0) : d = 0 :=
      Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz) (by omega)
    by_cases hz : ((u.1-v.1 : ℤ) : ZMod q) = 0
    · rw [hz,mul_zero] at rel
      exact Prod.ext (sub_eq_zero.mp (small _ xd hz)) (sub_eq_zero.mp (small _ yd rel))
    · exfalso
      apply ha
      refine Finset.mem_image.mpr ⟨(u.1-v.1,u.2-v.2),?_,?_⟩
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_Ico.mpr ⟨(abs_lt.mp xd).1.le,(abs_lt.mp xd).2⟩,
          Finset.mem_Ico.mpr ⟨(abs_lt.mp yd).1.le,(abs_lt.mp yd).2⟩⟩
      · exact (div_eq_iff hz).2 rel
