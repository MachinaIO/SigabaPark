import Definitions.Def_Foundations_Impl_HashSign

/-!
# Hash-and-sign (Theorem 13.1) with reductions of polynomial cost in the adversary

Boneh–Shoup (v0.6), Theorem 13.1 (p. 533). `Def_Foundations_Impl_HashSign` proves
`SIGadv[A, S'] ≤ SIGadv[B_S, S] + CRadv[B_H, H]` for any `B_S`, `B_H` with the reduction laws
(`advantage_le`), and security of `S'` when the reductions cost at most `R · cost A`
(`secure_of_reductions`).

**Why a polynomial in `cost A`.** The machines of the inlining kits (the core's
`Machine.inlineOracleInit`, the DAG's `InlineFwd.fwdMachine`) answer each query of `A` by a handler
routine whose clock is a fixed bound `Q` (or `q₀ + q₁ · |query|`) and which starts and ends with
its heads at the start of the encoded handler state. The collision finder `B_H` must record the
queried messages `m₁, m₂, …` (`HReductionLaw` hands the whole list to the post-processing), so
its handler state grows with the number of queries, and appending to it costs time linear in its
length: the inlined machine then runs in time `O(time(A)²)`. The post-processing (the search of
the recorded list, one `H` call per entry, with the re-entrant loop kit
`Def_Foundations_MachineLoop`, whose clock is quadratic in the number of rounds and the length of
the words it moves) is polynomial, not linear, in `time(A)` as well. Likewise the
post-processing of `B_S` must copy a signature `σ` of unbounded length (`PostS` asks for all
`σ`) inside a handler routine with a fixed clock. So the cost bounds that the kits give are
`K · c^d · cost(A)^e`; this file proves the theorem for such reductions.

**The bits arithmetic.** For an adversary with `cost A ≥ 2^λ` the bound `2^λ · SIGadv ≤ cost A`
is trivial (`SIGadv ≤ 1`). For `cost A < 2^λ`, `cost(A)^e ≤ 2^(λ (e − 1)) · cost A`, so a
reduction of cost `R · cost(A)^e` is one of cost `R · 2^(λ (e−1)) · cost A`, and
`secure_of_reductions`' condition `2^(λ+1) · R' ≤ 2^λ'` becomes `2^(e λ + 1) · R ≤ 2^λ'`.

## Main results

* `pow_le_of_lt`: `c^e ≤ 2^(λ (e − 1)) · c` for `1 ≤ e`, `c < 2^λ`;
* `secure_of_reductions_pow`: if `S` is secure with `λ_S` bits, `H` collision resistant with
  `λ_H` bits, and every adversary `A` has reductions with the laws and
  `cost B_S ≤ R_S · cost(A)^e`, `cost B_H ≤ R_H · cost(A)^e` (`1 ≤ e`), then `S'` is secure with
  `λ` bits as soon as `2^(e λ + 1) · R_S ≤ 2^λ_S` and `2^(e λ + 1) · R_H ≤ 2^λ_H`. For `e = 1` it
  is `secure_of_reductions`.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace HashSign

/-- For `1 ≤ e` and `c < 2^λ`: `c^e ≤ 2^(λ (e − 1)) · c`. -/
theorem pow_le_of_lt {c secBits e : ℕ} (he : 1 ≤ e) (hc : c < 2 ^ secBits) :
    c ^ e ≤ 2 ^ (secBits * (e - 1)) * c := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc.le f)

/-- `prob` is at most `1`. -/
theorem prob_le_one {α : Type} (μ : PMF α) (E : α → Prop) : prob μ E ≤ 1 := by
  unfold prob
  have h := outer_le_one μ {a | E a}
  have : (μ.toOuterMeasure {a | E a}).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa using this

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig} {impl : Impl Signature.sig}

/-- **Security of `S'`, given reductions of cost polynomial in the adversary**: with
`cost B_S ≤ R_S · cost(A)^e` and `cost B_H ≤ R_H · cost(A)^e` (`1 ≤ e`), `S'` is secure with `λ`
bits as soon as `2^(e λ + 1) · R_S ≤ 2^λ_S` and `2^(e λ + 1) · R_H ≤ 2^λ_H`. -/
theorem secure_of_reductions_pow (h : IsHashSignImpl secBits pS pH s hI impl)
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH)
    (hS : Signature.Secure pS s) (hH : CRHash.CollisionResistant pH hI) (RS RH e : ℕ)
    (he : 1 ≤ e)
    (hRS : 2 ^ (e * secBits + 1) * RS ≤ 2 ^ pS.secBits)
    (hRH : 2 ^ (e * secBits + 1) * RH ≤ 2 ^ pH.secBits)
    (hred : ∀ A : Machine 1, ∃ BS : Machine 1, ∃ BH : Machine,
      SReductionLaw secBits pS pH s hI A BS ∧ HReductionLaw secBits pS pH s hI A BH ∧
        BS.cost ≤ RS * A.cost ^ e ∧ BH.cost ≤ RH * A.cost ^ e) :
    Signature.Secure (params secBits pH) impl := by
  intro A
  unfold WinBits
  have hsec : (2 : ℝ) ^ (params secBits pH).secBits = 2 ^ secBits := rfl
  rw [hsec]
  by_cases hbig : 2 ^ secBits ≤ A.cost
  · have hp := prob_le_one (Signature.forgeExp (params secBits pH) impl none A)
      (Signature.Wins (params secBits pH))
    have h2 : (2 : ℝ) ^ secBits ≤ A.cost := by exact_mod_cast hbig
    calc (2 : ℝ) ^ secBits * prob (Signature.forgeExp (params secBits pH) impl none A)
          (Signature.Wins (params secBits pH)) ≤ 2 ^ secBits * 1 :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ A.cost := by rw [mul_one]; exact h2
  · have hlt : A.cost < 2 ^ secBits := by omega
    have hp := pow_le_of_lt (e := e) he hlt
    set F := 2 ^ (secBits * (e - 1)) with hF
    have hexp : secBits + 1 + secBits * (e - 1) = e * secBits + 1 := by
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    have hR : ∀ R L : ℕ, 2 ^ (e * secBits + 1) * R ≤ 2 ^ L →
        2 ^ (secBits + 1) * (F * R) ≤ 2 ^ L := fun R L hRL => by
      rw [hF, ← Nat.mul_assoc, ← pow_add, hexp]; exact hRL
    obtain ⟨BS, BH, hBS, hBH, hcS, hcH⟩ := hred A
    have hcS' : BS.cost ≤ F * RS * A.cost := hcS.trans (by
      calc RS * A.cost ^ e ≤ RS * (F * A.cost) := Nat.mul_le_mul_left _ hp
        _ = F * RS * A.cost := by ring)
    have hcH' : BH.cost ≤ F * RH * A.cost := hcH.trans (by
      calc RH * A.cost ^ e ≤ RH * (F * A.cost) := Nat.mul_le_mul_left _ hp
        _ = F * RH * A.cost := by ring)
    have hle := advantage_le h hwd hd A BS BH hBS hBH
    have hA : (0 : ℝ) ≤ A.cost := Nat.cast_nonneg _
    have t1 := term_le (P := prob (Signature.forgeExp pS s none BS) (Signature.Wins pS))
      (R := F * RS) (by exact_mod_cast hR RS _ hRS) ENNReal.toReal_nonneg (hS BS)
      (by exact_mod_cast hcS') hA
    have t2 := term_le (P := prob (CRHash.crExp pH hI BH) (fun w => w = true))
      (R := F * RH) (by exact_mod_cast hR RH _ hRH) ENNReal.toReal_nonneg (hH BH)
      (by exact_mod_cast hcH') hA
    calc (2 : ℝ) ^ secBits * prob (Signature.forgeExp (params secBits pH) impl none A)
          (Signature.Wins (params secBits pH))
        ≤ 2 ^ secBits * (prob (Signature.forgeExp pS s none BS) (Signature.Wins pS) +
            prob (CRHash.crExp pH hI BH) (fun w => w = true)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * (2 ^ secBits * prob (Signature.forgeExp pS s none BS) (Signature.Wins pS)) +
            2 * (2 ^ secBits * prob (CRHash.crExp pH hI BH) (fun w => w = true))) / 2 := by ring
      _ ≤ (A.cost + A.cost) / 2 := by gcongr
      _ = A.cost := by ring

end HashSign

end Foundations
