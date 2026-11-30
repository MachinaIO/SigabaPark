import Definitions.Def_Foundations_Impl_RSAHashCollision
import Definitions.Def_Foundations_RSATDF_MachAssembly

/-! # RSA unit challenges versus all residues
For a product of distinct primes, at least a quarter of the residues are units.
Every machine which inverts uniformly sampled unit challenges therefore inverts
the all-residue RSA challenge with at least a quarter of that probability.
The machine and its cost are identical in the two experiments. -/

namespace Foundations.RSAHashBridge
open SigabaNeo Cslib RSA
open scoped ENNReal

def units (n : ℕ) := (Finset.range n).filter (n.Coprime ·)

theorem units_nonempty {n : ℕ} (hn : 1<n) : (units n).Nonempty :=
  ⟨1,by simp [units,hn]⟩

theorem quarter {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    p*q ≤ 4*(units (p*q)).card := by
  change p*q ≤ 4*(p*q).totient
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),Nat.totient_prime hp,Nat.totient_prime hq]
  have h1 : p ≤ 2*(p-1) := by have := hp.two_le; omega
  have h2 : q ≤ 2*(q-1) := by have := hq.two_le; omega
  exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)

noncomputable def uniformUnit (n : ℕ) : PMF ℕ :=
  if h : 1<n then Probability.PMF.uniformOfFinset (units n) (units_nonempty h) else PMF.pure 0

theorem pointwise {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (x : ℕ) :
    uniformUnit (p*q) x ≤ 4 * uniformBelow (p*q) x := by
  have hn : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  rw [uniformUnit,dif_pos hn,Probability.PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ units (p*q)
  · rw [if_pos hx,RSATDF.uniformBelow_apply_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)]
    have hs := (units_nonempty hn).card_pos
    have hb := quarter hp hq hne
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hn.le.trans_lt' (by decide : 0<1))).mpr
    simpa using (show ((p*q:ℕ):ℝ) ≤ 4*((units (p*q)).card:ℝ) by exact_mod_cast hb)
  · simp [hx]

noncomputable def instances (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    PMF (List Bool × Set (List Bool)) :=
  (modLaw rp h).bind fun pq => (uniformUnit (pq.1*pq.2)).map fun x =>
    (rsaWord rp (pq.1*pq.2) (x^rp.e % (pq.1*pq.2)),{natWord (2*rp.primeBits) x})

theorem instance_le (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (z) :
    instances rp h z ≤ 4*rsaInstances rp z := by
  classical
  rw [instances,rsaInstances,dif_pos h,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro pq
  by_cases hmem : pq ∈ (modLaw rp h).support
  · have inP : pq ∈ primePairs rp.primeBits rp.e := by
      unfold modLaw at hmem
      rwa [Probability.PMF.mem_support_uniformOfFinset_iff] at hmem
    obtain ⟨hp,hq,hn,-⟩ := RSATDF.MachAssembly.primePairs_facts inP
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [PMF.map_apply,PMF.map_apply,← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    split_ifs <;> simp [pointwise hp hq hn]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem,zero_mul,zero_mul,mul_zero]

theorem solve_le (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) (B : Machine) :
    B.solveProb (instances rp h) ≤ 4*B.solveProb (rsaInstances rp) := by
  let f := fun z : List Bool × Set (List Bool) => (B.run z.1).toOuterMeasure z.2
  have hf (z) : f z ≤ 1 := ((B.run z.1).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
  let ν := rsaInstances rp
  have hv : (∑' z, ν z * f z) ≤ 1 := by
    calc _ ≤ ∑' z, ν z := ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right (bot_le) (hf z)
         _ = _ := ν.tsum_coe
  have he : (∑' z, instances rp h z * f z) ≤ 4 * ∑' z, ν z * f z := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun z => (mul_le_mul_of_nonneg_right (instance_le rp h z) bot_le).trans_eq (mul_assoc _ _ _)
  have hfin : (4 * ∑' z, ν z * f z : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top hv)
  simpa only [NumberKit.solveProb_eq,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ν,f] using
    ENNReal.toReal_mono hfin he

end Foundations.RSAHashBridge
