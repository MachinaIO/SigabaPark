import Definitions.Def_Foundations_RSATDF_Sampler

open SigabaNeo Foundations

namespace MRHalf

open Foundations.RSATDF

/-- **Counting**: if `w` is invertible (`w^(k+1) = 1`) and `w^m ∉ {±1}`, then the set
`H = {x : x^m = ±1}` of `ZMod N`, its translate `w H` and `{0}` are pairwise disjoint, so
`2 |H| + 1 ≤ N`. -/
theorem card_H_le {N : ℕ} [NeZero N] (hN : 1 < N) (m : ℕ) (hm : 0 < m) (w : ZMod N) (k : ℕ)
    (hk : w ^ (k + 1) = 1) (hw : ¬ (w ^ m = 1 ∨ w ^ m = -1)) :
    2 * (Finset.univ.filter (fun x : ZMod N => x ^ m = 1 ∨ x ^ m = -1)).card + 1 ≤ N := by
  classical
  have : Fact (1 < N) := ⟨hN⟩
  set H := Finset.univ.filter (fun x : ZMod N => x ^ m = 1 ∨ x ^ m = -1) with hHdef
  have hmem : ∀ x, x ∈ H ↔ (x ^ m = 1 ∨ x ^ m = -1) := fun x => by simp [hHdef]
  have hcancel : ∀ x, x = w ^ k * (w * x) := fun x => by
    rw [← mul_assoc, ← pow_succ, hk, one_mul]
  have hinj : Function.Injective (fun x : ZMod N => w * x) := fun x y hxy => by
    simp only at hxy
    rw [hcancel x, hcancel y, hxy]
  have h0H : (0 : ZMod N) ∉ H := by
    rw [hmem, zero_pow hm.ne']
    rintro (h | h)
    · exact zero_ne_one h
    · exact one_ne_zero (neg_eq_zero.mp h.symm)
  have hdisj : Disjoint H (H.image (fun x => w * x)) := by
    rw [Finset.disjoint_left]
    intro y hyH hyI
    obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hyI
    rw [hmem, mul_pow] at hyH
    rw [hmem] at hxH
    apply hw
    rcases hxH with hx | hx <;> rw [hx] at hyH
    · simpa using hyH
    · rcases hyH with h | h
      · right; linear_combination -h
      · left; linear_combination -h
  have h0I : (0 : ZMod N) ∉ H ∪ H.image (fun x => w * x) := by
    rw [Finset.mem_union, not_or]
    refine ⟨h0H, fun h => ?_⟩
    obtain ⟨x, hxH, hx0⟩ := Finset.mem_image.mp h
    have : x = 0 := by rw [hcancel x, hx0, mul_zero]
    exact h0H (this ▸ hxH)
  have hcard := Finset.card_le_univ (insert (0 : ZMod N) (H ∪ H.image (fun x => w * x)))
  rw [Finset.card_insert_of_notMem h0I, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, ZMod.card] at hcard
  omega

/-- **A witness outside `H`**: for `n = p r` with `p` an odd prime, `r > 1` odd, `p ∤ m` and some
`y` with `y^m = −1`, there is an invertible `w` with `w^m ∉ {±1}`. If `p ∣ r`, take `w = 1 + r`
(`r² ≡ 0`, so `w^k = 1 + k r` and `w^{2m} ≠ 1`); otherwise `p, r` are coprime and `w` is the CRT
lift of `(y mod p, 1)`, with `w^m ≡ (−1, 1)`. -/
theorem witness (n p r : ℕ) (hn : n = p * r) (hp : p.Prime) (hp2 : 2 < p) (hr : 1 < r)
    (hrodd : r % 2 = 1) (m : ℕ) (hpm : ¬ p ∣ m) (y : ZMod n) (hy : y ^ m = -1) :
    ∃ (w : ZMod n) (k : ℕ), w ^ (k + 1) = 1 ∧ ¬ (w ^ m = 1 ∨ w ^ m = -1) := by
  subst hn
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hpm (h ▸ dvd_zero p)
  by_cases hpr : p ∣ r
  · -- `p² ∣ n`
    set t : ZMod (p * r) := ((r : ℕ) : ZMod (p * r)) with ht
    have htt : t * t = 0 := by
      rw [ht, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul_right hpr r
    have hpow : ∀ k : ℕ, (1 + t) ^ k = 1 + (k : ZMod (p * r)) * t := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih]; push_cast; linear_combination (k : ZMod (p * r)) * htt
    refine ⟨1 + t, p - 1, ?_, ?_⟩
    · rw [hpow, Nat.sub_add_cancel hp.one_lt.le, ht, ← Nat.cast_mul, ZMod.natCast_self, add_zero]
    · intro h
      have h2 : (1 + t) ^ (2 * m) = 1 := by
        rw [pow_mul']
        rcases h with h | h <;> rw [h] <;> norm_num
      rw [hpow, add_eq_left, ht, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2
      have : p ∣ 2 * m := Nat.dvd_of_mul_dvd_mul_right (by omega) h2
      rcases (Nat.Prime.dvd_mul hp).mp this with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · exact hpm h
  · have hcop : p.Coprime r := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpr
    have : Fact (2 < p) := ⟨hp2⟩
    have : Fact (2 < r) := ⟨by omega⟩
    let e := ZMod.chineseRemainder hcop
    let w := e.symm ((e y).1, 1)
    have hew : e w = ((e y).1, 1) := e.apply_symm_apply _
    have hwm : e (w ^ m) = (-1, 1) := by
      rw [map_pow, hew, Prod.pow_mk, one_pow]
      congr 1
      rw [← Prod.pow_fst, ← map_pow, hy, map_neg, map_one]
      rfl
    refine ⟨w, 2 * m - 1, ?_, ?_⟩
    · apply e.injective
      rw [Nat.sub_add_cancel (by omega), pow_mul', map_pow, hwm, map_one]
      ext <;> simp
    · rintro (h | h)
      · rw [h, map_one] at hwm
        exact ZMod.neg_one_ne_one (congrArg Prod.fst hwm).symm
      · rw [h, map_neg, map_one] at hwm
        exact ZMod.neg_one_ne_one (congrArg Prod.snd hwm)

theorem cast_eq_one {n a k : ℕ} (h : a ^ k % n = 1) : ((a : ZMod n)) ^ k = 1 := by
  have : ((a ^ k : ℕ) : ZMod n) = ((a ^ k % n : ℕ) : ZMod n) := (ZMod.natCast_mod _ _).symm
  rw [h] at this
  exact_mod_cast this

theorem cast_eq_neg_one {n a k : ℕ} (hn : 1 ≤ n) (h : a ^ k % n = n - 1) :
    ((a : ZMod n)) ^ k = -1 := by
  have : ((a ^ k : ℕ) : ZMod n) = ((a ^ k % n : ℕ) : ZMod n) := (ZMod.natCast_mod _ _).symm
  rw [h, Nat.cast_sub hn, ZMod.natCast_self] at this
  push_cast at this
  simpa using this

end MRHalf

open MRHalf in
theorem solution :
    RSATDF.MRLiarsHalf := by
  classical
  intro n hn1 hodd hnp
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have hsd : 2 ^ RSATDF.mrS n * RSATDF.mrD n = n - 1 := RSATDF.two_pow_mrS_mul_mrD n
  have hd_odd : ¬ 2 ∣ RSATDF.mrD n := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hs1 : 1 ≤ RSATDF.mrS n :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp (by omega)
  set s := RSATDF.mrS n with hs
  set d := RSATDF.mrD n with hd
  let P : ℕ → Prop := fun i => i < s ∧ ∃ x : ZMod n, x ^ (2 ^ i * d) = -1
  have hP0 : P 0 := ⟨hs1, -1, by
    rw [pow_zero, one_mul]; exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))⟩
  set j := Nat.findGreatest P s with hj
  have hPj : P j := Nat.findGreatest_spec (Nat.zero_le s) hP0
  have hle : ∀ i, P i → i ≤ j := fun i hi => Nat.le_findGreatest hi.1.le hi
  set m := 2 ^ j * d with hmdef
  have hliar : ∀ a, RSATDF.MRLiar n a → ((a : ZMod n)) ^ m = 1 ∨ (a : ZMod n) ^ m = -1 := by
    intro a ha
    rcases ha with h | ⟨i, hi, h⟩
    · left
      rw [hmdef, mul_comm, pow_mul, cast_eq_one h, one_pow]
    · have hx := cast_eq_neg_one (by omega) h
      have hij : i ≤ j := hle i ⟨hi, _, hx⟩
      have : m = 2 ^ i * d * 2 ^ (j - i) := by
        rw [hmdef, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hij]
      rw [this, pow_mul, hx]
      exact neg_one_pow_eq_or _ _
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨r, hr⟩ := hpn
  have hp2 : 2 < p := by
    rcases hp.eq_two_or_odd' with h | h
    · subst h; omega
    · have := hp.two_le; obtain ⟨c, hc⟩ := h; omega
  have hr1 : 1 < r := by
    rcases Nat.lt_or_ge 1 r with h | h
    · exact h
    · interval_cases r
      · omega
      · rw [mul_one] at hr; exact absurd (hr ▸ hp) hnp
  have hrodd : r % 2 = 1 := by
    rcases Nat.even_or_odd r with ⟨c, hc⟩ | h
    · have : 2 ∣ n := ⟨p * c, by rw [hr, hc]; ring⟩
      omega
    · exact Nat.odd_iff.mp h
  have hpm : ¬ p ∣ m := by
    intro hpm
    have hmn : m ∣ n - 1 := by
      rw [← hsd, hmdef]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hPj.1.le) d
    have h1 : p ∣ n - (n - 1) := Nat.dvd_sub (⟨r, hr⟩) (hpm.trans hmn)
    rw [show n - (n - 1) = 1 by omega] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨y, hy⟩ := hPj.2
  obtain ⟨w, k, hk, hw⟩ := witness n p r hr hp hp2 hr1 hrodd m hpm y hy
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hpm (h ▸ dvd_zero p)
  have hcount := card_H_le hn1 m hm0 w k hk hw
  have hsub : ((Finset.range n).filter (RSATDF.MRLiar n)).card ≤
      (Finset.univ.filter (fun x : ZMod n => x ^ m = 1 ∨ x ^ m = -1)).card := by
    refine Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod n)) (fun a ha => ?_) ?_
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha
      simpa using hliar a ha.2
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      have := congrArg ZMod.val hab
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
      exact this
  omega
