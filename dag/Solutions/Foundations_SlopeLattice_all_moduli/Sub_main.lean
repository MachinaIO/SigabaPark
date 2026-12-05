import Definitions.Def_Foundations_SlopeLatticeCounting

open Foundations SlopeLattice

theorem solution (q r : ℕ) [NeZero q] :
    ∃ bad : Finset (ZMod q), bad.card ≤ 16*r^2 ∧
      ∀ a ∉ bad, ∀ g : ℤ × ℤ,
        {u : ℤ × ℤ | (u.2 : ZMod q) = a*(u.1 : ZMod q) ∧
          |u.1-g.1| < (r:ℤ) ∧ |u.2-g.2| < (r:ℤ)}.Subsingleton := by
  classical
  by_cases hr : 2*r ≤ q
  · let B := 2*r
    let bad := (Finset.range B).biUnion (fun s => strip q B s)
    refine ⟨bad,Finset.card_biUnion_le.trans ?_,?_⟩
    · calc
        _ ≤ ∑ _s ∈ Finset.range B, 4*B := Finset.sum_le_sum (fun s hs => strip_card _ _ _ (Finset.mem_range.mp hs).le)
        _ = 16*r^2 := by simp [B]; ring
    · intro a ha g u hu v hv
      obtain ⟨hu,hux,huy⟩ := hu
      obtain ⟨hv,hvx,hvy⟩ := hv
      have xd : |u.1-v.1| < (B:ℤ) := by
        rw [abs_lt] at hux hvx ⊢; dsimp [B]; push_cast; omega
      have yd : |u.2-v.2| < (B:ℤ) := by
        rw [abs_lt] at huy hvy ⊢; dsimp [B]; push_cast; omega
      have rel : ((u.2-v.2 : ℤ) : ZMod q) = a*((u.1-v.1 : ℤ) : ZMod q) := by
        push_cast; rw [hu,hv,mul_sub]
      have exclude (d y : ℤ) (hd : 0 < d) (hb : d < (B:ℤ)) (hy : |y| < (B:ℤ))
          (he : (y : ZMod q) = a*(d : ZMod q)) : False := by
        have ds : (d.toNat:ℤ) = d := Int.toNat_of_nonneg hd.le
        apply ha
        apply Finset.mem_biUnion.mpr
        refine ⟨d.toNat,Finset.mem_range.mpr (by omega),mem_strip (by omega) a y hy ?_⟩
        rw [← Int.cast_natCast, ds]; exact he
      rcases lt_trichotomy (u.1-v.1) 0 with h|h|h
      · exfalso
        exact exclude (v.1-u.1) (v.2-u.2) (by omega) (by rw [abs_lt] at xd; omega)
          (by rwa [abs_sub_comm]) (by push_cast; rw [hv,hu,mul_sub])
      · have hz : ((u.2-v.2 : ℤ) : ZMod q) = 0 := by simpa [h] using rel
        have e := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          (lt_of_lt_of_le yd (by exact_mod_cast hr))
        exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp e)
      · exact (exclude _ _ h (abs_lt.mp xd).2 yd rel).elim
  · refine ⟨Finset.univ,?_,by simp⟩
    simp only [Finset.card_univ,ZMod.card]
    nlinarith [Nat.le_mul_self r]
