import Definitions.Def_Foundations_Impl_RSAHashUnitBridge

/-! # Finite-coin sampling of public RSA hash parameters
Each accepted unit is sampled from an independent two-prime-width word.
The value one serves as the unit fallback after all trials are exhausted. -/

namespace Foundations.RSAHashBridge
open RSA RSATDF NumberKit Cslib
open scoped ENNReal

noncomputable def unitLoop (width n T : ℕ) : PMF ℕ :=
  (tryLoop (uniformBelow (2^width)) (units n) T).map (·.getD 1)

noncomputable def publicSampler (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  (pairSampler rp T fb).bind fun pq =>
    (unitLoop (2*rp.primeBits) (modOf pq) T).map (Prod.mk (modOf pq))

noncomputable def publicIdeal (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    PMF (ℕ × ℕ) :=
  (modLaw rp h).bind fun pq => (uniformUnit (modOf pq)).map (Prod.mk (modOf pq))

theorem public_dominated (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty)
    (hℓ : 1 ≤ rp.primeBits) (T : ℕ) (fb : ℕ × ℕ) :
    Dominated (publicSampler rp T fb) (publicIdeal rp h) 1
      (primeRate rp ^ T + primeRate rp ^ T + (15/16 : ℝ)^T) := by
  have hr := primeRate_nonneg rp hℓ
  apply dominated_bind (add_nonneg (pow_nonneg hr T) (pow_nonneg hr T))
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 15/16) T) (pairSampler_dominated rp h hℓ T fb)
  intro pq hpq
  rw [modLaw, Probability.PMF.mem_support_uniformOfFinset_iff] at hpq
  obtain ⟨hp,hq,hne,-⟩ := MachAssembly.primePairs_facts hpq
  simp only [primePairs,Finset.mem_filter,Finset.mem_product] at hpq
  have bp := mem_goodPrimes hpq.1.1
  have bq := mem_goodPrimes hpq.1.2
  let N := 2^(2*rp.primeBits)
  let n := modOf pq
  have hn : 1<n := by change 1<pq.1*pq.2; nlinarith [hp.two_le,hq.two_le]
  have hN : 0<N := by dsimp [N]; positivity
  have hhi : n<N := by
    dsimp [n,modOf,N]
    rw [pow_mul',sq]
    exact Nat.mul_lt_mul'' bp.2 bq.2
  have hfour : N ≤ 4*n := by
    dsimp [n,modOf,N]
    rw [pow_mul',sq,two_pow_eq hℓ]
    nlinarith [Nat.mul_le_mul bp.1 bq.1]
  have hcard : N ≤ 16*(units n).card := by have b : n ≤ 4*(units n).card := quarter hp hq hne; omega
  apply dominated_map
  have hu := tryLoop_dominated (uniformBelow N) (units n) (units_nonempty hn) (N : ℝ≥0∞)⁻¹
    (fun a ha => uniformBelow_apply_of_lt ((Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans hhi))
    T (δ := (15/16 : ℝ)^T) (by
      apply pow_defect_le _ _ hN _ (by norm_num)
      have b : (N:ℝ) ≤ 16*((units n).card:ℝ) := by exact_mod_cast hcard
      have pos : (0:ℝ)<N := by exact_mod_cast hN
      rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ pos]
      linarith)
  have hd := dominated_map hu (fun o => o.getD 1)
  rw [PMF.map_comp] at hd
  change Dominated _ ((Probability.PMF.uniformOfFinset (units n) _).map id) _ _ at hd
  rw [PMF.map_id] at hd
  change Dominated (unitLoop (2*rp.primeBits) n T) (uniformUnit n) _ _
  rw [uniformUnit,dif_pos hn]
  exact hd

end Foundations.RSAHashBridge
