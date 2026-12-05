import Definitions.Def_Foundations_RSATDF_MRBasesNZ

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
theorem solution :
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
