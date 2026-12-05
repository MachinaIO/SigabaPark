import Definitions.Def_Foundations_RSATDF_Sampler

open SigabaNeo Foundations

namespace MRCount

open Foundations.RSATDF

theorem mrLiar_mod (n a : ℕ) : MRLiar n (a % n) ↔ MRLiar n a := by
  unfold MRLiar
  simp only [← Nat.pow_mod]

/-- The liars below `N`. -/
def liarsBelow (N n : ℕ) : Finset ℕ := (Finset.range N).filter (MRLiar n)

theorem card_liarsBelow_le (N n : ℕ) (hn : 0 < n) :
    (liarsBelow N n).card ≤ (N / n + 1) * (liarsBelow n n).card := by
  rw [← Finset.card_range (N / n + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun a => (a / n, a % n)) (fun a ha => ?_) ?_
  · simp only [liarsBelow, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, liarsBelow,
      Finset.mem_filter]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.le), Nat.mod_lt _ hn,
      (mrLiar_mod n a).mpr ha.2⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hab.1, hab.2]

theorem two_mul_card_le (h : MRLiarsHalf) (N n : ℕ) (h1 : 1 < n) (hodd : n % 2 = 1)
    (hc : ¬ n.Prime) : 2 * (liarsBelow N n).card ≤ N + n := by
  have hL := h n h1 hodd hc
  have hb := card_liarsBelow_le N n (by omega)
  have : (N / n + 1) * (n - 1) ≤ N + n := by
    have h2 : N / n * n ≤ N := Nat.div_mul_le_self N n
    have h3 : N / n * (n - 1) ≤ N / n * n := Nat.mul_le_mul_left _ (by omega)
    rw [add_mul, one_mul]; omega
  calc 2 * (liarsBelow N n).card ≤ (N / n + 1) * (2 * (liarsBelow n n).card) := by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hb
    _ ≤ (N / n + 1) * (n - 1) := Nat.mul_le_mul_left _ (by simpa [liarsBelow] using hL)
    _ ≤ N + n := this

end MRCount

open MRCount in
theorem solution :
    RSATDF.MRLiarsHalf → RSATDF.MRBasesExist := by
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
  -- the odd composites below `2^ℓ`
  let Cs : Finset ℕ := (Finset.range (2 ^ ℓ)).filter fun n => 1 < n ∧ n % 2 = 1 ∧ ¬ n.Prime
  let U : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range N
  let bad : ℕ → Finset (Fin k → ℕ) := fun n => Fintype.piFinset fun _ => liarsBelow N n
  have hbad : ∀ n ∈ Cs, 8 ^ k * (bad n).card ≤ 5 ^ k * N ^ k := fun n hn => by
    simp only [Cs, Finset.mem_filter, Finset.mem_range] at hn
    have h2 := two_mul_card_le h N n hn.2.1 hn.2.2.1 hn.2.2.2
    have h8 : 8 * (liarsBelow N n).card ≤ 5 * N := by omega
    simp only [bad, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h8 k
  have hU : U.card = N ^ k := by
    simp [U, Fintype.card_piFinset, Finset.prod_const]
  have hsum : 8 ^ k * (Cs.biUnion bad).card ≤ 2 ^ ℓ * (5 ^ k * N ^ k) := by
    calc 8 ^ k * (Cs.biUnion bad).card ≤ 8 ^ k * ∑ n ∈ Cs, (bad n).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ n ∈ Cs, 8 ^ k * (bad n).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _n ∈ Cs, 5 ^ k * N ^ k := Finset.sum_le_sum hbad
      _ = Cs.card * (5 ^ k * N ^ k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ ℓ * (5 ^ k * N ^ k) := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_filter_le _ _).trans (by simp)
  have hlt : (Cs.biUnion bad).card < U.card := by
    rw [hU]
    have hpow : 2 ^ ℓ * 5 ^ k < 8 ^ k := by
      rw [hk, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hNk : 0 < N ^ k := by positivity
    have : 8 ^ k * (Cs.biUnion bad).card < 8 ^ k * N ^ k := by
      calc 8 ^ k * (Cs.biUnion bad).card ≤ 2 ^ ℓ * (5 ^ k * N ^ k) := hsum
        _ = (2 ^ ℓ * 5 ^ k) * N ^ k := by ring
        _ < 8 ^ k * N ^ k := Nat.mul_lt_mul_of_pos_right hpow hNk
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
    refine ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, fun hl => hj ?_⟩
    have := Fintype.mem_piFinset.mp hfU j
    simp only [liarsBelow, Finset.mem_filter]
    exact ⟨this, hl⟩
