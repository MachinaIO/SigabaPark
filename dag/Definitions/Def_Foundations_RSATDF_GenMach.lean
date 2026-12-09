import Definitions.Def_Foundations_RSATDF_GenCost

/-!
# The RSA key generator machine: its output law

`run_mach`: on every input, the machine `mach` (width `W = dWidth rp`, `ew = e` in `W` bits) has
the law of `RSATDF.pairSampler rp T fb` mapped to `(natWord (2ℓ) (pq), skWord rp (pq) (dOf pq))`,
and `dOf_spec`: `dOf` is a `W`-bit inverse of `e` modulo `(p − 1)(q − 1)` on every pair of
distinct good primes.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog MachCommon RSA

theorem width_facts (rp : RSA.Params) (hadm : RSA.Admissible rp) :
    3 ≤ rp.primeBits ∧ 2 * rp.primeBits + 1 ≤ dWidth rp ∧ rp.e < 2 ^ dWidth rp := by
  obtain ⟨h1, -, h3, -⟩ := hadm
  have hs : 1 ≤ rp.e.size := Nat.size_pos.mpr (by omega)
  refine ⟨by omega, by unfold dWidth; omega, ?_⟩
  exact lt_of_lt_of_le (Nat.lt_size_self rp.e)
    (Nat.pow_le_pow_right (by norm_num) (by unfold dWidth; omega))

namespace Cfg

variable (c : Cfg)

/-- **The output law of the key generator machine.** -/
theorem run_mach (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (hadm : RSA.Admissible rp)
    (hs : c.Spec rp.primeBits (dWidth rp)) (hfb : fb ∈ RSA.primePairs rp.primeBits rp.e)
    (x : List Bool) :
    (c.mach rp.primeBits (dWidth rp) T (toBits (dWidth rp) rp.e) fb).run x =
      (RSATDF.pairSampler rp T fb).map fun pq =>
        encodeTuple [natWord (2 * rp.primeBits) (pq.1 * pq.2),
          skWord rp (pq.1 * pq.2) (c.dOf (dWidth rp) rp.e pq)] := by
  obtain ⟨hℓ, h2W, he⟩ := width_facts rp hadm
  rw [mach, XProg.run_toMachineB _ (c.wf_gProg T _ fb hs.wfP hs.wfQ), c.inputStore_St,
    c.law_gProg_out fb hs hℓ h2W he hfb, pairSampler_eq, PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, outW, skWord, natWord_eq_toBits]

/-- **The trapdoor computed for a pair of distinct good primes.** -/
theorem dOf_spec (rp : RSA.Params) (hadm : RSA.Admissible rp)
    (hs : c.Spec rp.primeBits (dWidth rp)) (pq : ℕ × ℕ)
    (hpq : pq ∈ RSA.primePairs rp.primeBits rp.e) :
    c.dOf (dWidth rp) rp.e pq < 2 ^ dWidth rp ∧
      rp.e * c.dOf (dWidth rp) rp.e pq % ((pq.1 - 1) * (pq.2 - 1)) = 1 := by
  obtain ⟨hℓ, h2W, he⟩ := width_facts rp hadm
  obtain ⟨hp, hq, hne, -, hpq2⟩ := MachAssembly.primePairs_facts hpq
  simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product] at hpq
  have bp := RSATDF.mem_goodPrimes hpq.1.1
  have bq := RSATDF.mem_goodPrimes hpq.1.2
  have h4 := two_pow_le hℓ
  have hφ1 : 1 < (pq.1 - 1) * (pq.2 - 1) := by
    have : 3 * 3 ≤ (pq.1 - 1) * (pq.2 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hφW : (pq.1 - 1) * (pq.2 - 1) < 2 ^ dWidth rp := by
    calc (pq.1 - 1) * (pq.2 - 1) ≤ pq.1 * pq.2 := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ < 2 ^ (2 * rp.primeBits) := hpq2
      _ ≤ 2 ^ dWidth rp := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcop : Nat.Coprime rp.e ((pq.1 - 1) * (pq.2 - 1)) :=
    Nat.Coprime.mul_right (Finset.mem_filter.mp hpq.1.1).2.2 (Finset.mem_filter.mp hpq.1.2).2.2
  obtain ⟨hlen, hinv⟩ := (hs.runQ rp.e _ he hφW hφ1).2 hcop
  refine ⟨?_, ?_⟩
  · have := val_lt (Prog.run c.Q (c.inQ (toBits (dWidth rp) rp.e)
      (toBits (dWidth rp) ((pq.1 - 1) * (pq.2 - 1)))) c.oQ)
    rw [hlen] at this; exact this
  · unfold dOf; rw [Nat.mul_comm]; exact hinv

end Cfg

end Foundations.RSATDF.Gen
