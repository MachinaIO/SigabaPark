import Definitions.Def_Foundations_RSATDF_MRBasesNZ

/-! # Public Miller–Rabin bases for RSA key exchange
Named versions of the existing DAG proofs of mr_liars_half and mr_bases_nz_of_liars_half,
whose solution entry points otherwise share the same unqualified name.
-/
namespace Foundations.RSAExchangeBases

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
theorem half :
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


open SigabaNeo Foundations

namespace MRCountNZ

open Foundations.RSATDF

theorem mrLiar_mod (n a : ℕ) : MRLiar n (a % n) ↔ MRLiar n a := by
  unfold MRLiar
  simp only [← Nat.pow_mod]

/-- The bad bases below `N` for `n`: strong liars and multiples of `n`. -/
def badBelow (N n : ℕ) : Finset ℕ := (Finset.range N).filter fun a => MRLiar n a ∨ a % n = 0

theorem card_badBelow_le (N n : ℕ) (hn : 0 < n) :
    (badBelow N n).card ≤ (N / n + 1) * (((Finset.range n).filter (MRLiar n)).card + 1) := by
  classical
  have hR : (insert 0 ((Finset.range n).filter (MRLiar n))).card ≤
      ((Finset.range n).filter (MRLiar n)).card + 1 := Finset.card_insert_le _ _
  refine le_trans ?_ (Nat.mul_le_mul_left _ hR)
  rw [← Finset.card_range (N / n + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun a => (a / n, a % n)) (fun a ha => ?_) ?_
  · simp only [badBelow, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_insert, Finset.mem_filter]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.le), ?_⟩
    rcases ha.2 with h | h
    · exact Or.inr ⟨Nat.mod_lt _ hn, (mrLiar_mod n a).mpr h⟩
    · exact Or.inl h
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hab.1, hab.2]

theorem four_mul_card_le (h : MRLiarsHalf) (ℓ N n : ℕ) (hN : 4 * 2 ^ ℓ ≤ N) (hnl : n < 2 ^ ℓ)
    (h1 : 1 < n) (hodd : n % 2 = 1) (hc : ¬ n.Prime) : 4 * (badBelow N n).card ≤ 3 * N := by
  have hL := h n h1 hodd hc
  have hb := card_badBelow_le N n (by omega)
  have h5 : 5 ≤ n := by
    by_contra h5
    have h3 : n = 3 := by omega
    exact hc (h3 ▸ Nat.prime_three)
  set L := ((Finset.range n).filter (MRLiar n)).card
  have h2 : N / n * n ≤ N := Nat.div_mul_le_self N n
  have h3 : N / n ≤ N / 5 := Nat.div_le_div_left h5 (by norm_num)
  have h4 : 5 * (N / 5) ≤ N := Nat.mul_div_le N 5
  have key : 2 * ((N / n + 1) * (L + 1)) ≤ (N / n + 1) * (n + 1) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hexp : (N / n + 1) * (n + 1) = N / n * n + N / n + n + 1 := by ring
  have : 2 * (badBelow N n).card ≤ N + N / n + n + 1 := by
    calc 2 * (badBelow N n).card ≤ 2 * ((N / n + 1) * (L + 1)) := Nat.mul_le_mul_left 2 hb
      _ ≤ N / n * n + N / n + n + 1 := hexp ▸ key
      _ ≤ N + N / n + n + 1 := by omega
  omega

end MRCountNZ

open MRCountNZ in
theorem bases :
    RSATDF.MRLiarsHalf → RSATDF.MRBasesNZExist := by
  intro h ℓ
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · refine ⟨∅, by simp, by simp, fun n hn h1 _ _ => ?_⟩
    have : 2 ^ ℓ ≤ 2 := by
      calc 2 ^ ℓ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    omega
  classical
  set N := 2 ^ (2 * ℓ) with hN
  set k := 3 * ℓ with hk
  have hNpos : 0 < N := by positivity
  have h4 : 4 * 2 ^ ℓ ≤ N := by
    rw [hN, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ)
  let Cs : Finset ℕ := (Finset.range (2 ^ ℓ)).filter fun n => 1 < n ∧ n % 2 = 1 ∧ ¬ n.Prime
  let U : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range N
  let bad : ℕ → Finset (Fin k → ℕ) := fun n => Fintype.piFinset fun _ => badBelow N n
  have hbad : ∀ n ∈ Cs, 4 ^ k * (bad n).card ≤ 3 ^ k * N ^ k := fun n hn => by
    simp only [Cs, Finset.mem_filter, Finset.mem_range] at hn
    have h8 := four_mul_card_le h ℓ N n h4 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    simp only [bad, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h8 k
  have hU : U.card = N ^ k := by
    simp [U, Fintype.card_piFinset, Finset.prod_const]
  have hsum : 4 ^ k * (Cs.biUnion bad).card ≤ 2 ^ ℓ * (3 ^ k * N ^ k) := by
    calc 4 ^ k * (Cs.biUnion bad).card ≤ 4 ^ k * ∑ n ∈ Cs, (bad n).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ n ∈ Cs, 4 ^ k * (bad n).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _n ∈ Cs, 3 ^ k * N ^ k := Finset.sum_le_sum hbad
      _ = Cs.card * (3 ^ k * N ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ ℓ * (3 ^ k * N ^ k) := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_filter_le _ _).trans (by simp)
  have hlt : (Cs.biUnion bad).card < U.card := by
    rw [hU]
    have hpow : 2 ^ ℓ * 3 ^ k < 4 ^ k := by
      rw [hk, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hNk : 0 < N ^ k := by positivity
    have : 4 ^ k * (Cs.biUnion bad).card < 4 ^ k * N ^ k := by
      calc 4 ^ k * (Cs.biUnion bad).card ≤ 2 ^ ℓ * (3 ^ k * N ^ k) := hsum
        _ = (2 ^ ℓ * 3 ^ k) * N ^ k := by ring
        _ < 4 ^ k * N ^ k := Nat.mul_lt_mul_of_pos_right hpow hNk
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨f, hfU, hfbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp [hk])
  · intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    have := Fintype.mem_piFinset.mp hfU j
    simpa using this
  · intro n hn h1 hodd hc
    have hnC : n ∈ Cs := by simp [Cs, hn, h1, hodd, hc]
    have hnot : f ∉ bad n := fun hf => hfbad (Finset.mem_biUnion.mpr ⟨n, hnC, hf⟩)
    simp only [bad, Fintype.mem_piFinset, not_forall] at hnot
    obtain ⟨j, hj⟩ := hnot
    have hfj := Fintype.mem_piFinset.mp hfU j
    simp only [badBelow, Finset.mem_filter, not_and, not_or] at hj
    obtain ⟨hl, hz⟩ := hj hfj
    exact ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hz, hl⟩

end Foundations.RSAExchangeBases
