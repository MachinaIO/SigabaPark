import Definitions.Def_Foundations_RSATDF_InvMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lemmas for the RSA trapdoor machines (`Foundations.RSATDF.machines_of_progs`)

Machine-independent pieces of the assembly of the RSA trapdoor machines:

* **RSA correctness** (`rsa_inv`): for distinct primes `p, q`, `e d ≡ 1 (mod (p − 1)(q − 1))` and
  **every** `x < n = pq` (not only units), `(x^e mod n)^d mod n = x` (Fermat in each factor and
  the Chinese remainder theorem). This is what `TDF.Correct` (1) asks of `F` and `I`.
* **Rejection loops from fair coins drawn up front** (`map_firstGood`): scanning `T` blocks of `m`
  uniform bits and keeping the first block whose image is in `S` has exactly the law of
  `tryLoop ((uniformList m).map f) S T`. So a machine that draws all its coins first and then runs
  a deterministic scan realizes the loops of `idealTriples` exactly.
* **Uniform words** (`uniformBelow_two_pow`): `val` of `k` uniform bits is `uniformBelow (2^k)`,
  and the `ℓ`-bit candidates `2^{ℓ−1} + val u` (`ℓ − 1` coins) are `primeCand ℓ`
  (`primeCand_eq`).
* **The support of the `x`-loop** (`mem_support_xLoop`): with at least one try, every `x < n` can be
  drawn, and only those (or `none`); so an inverter whose output is always below `n` lands in the
  support of the sampler, as `TDF.Correct` (2) requires.
-/

namespace Foundations.RSATDF.MachineLemmas

open SigabaNeo Foundations RSA NumberKit Cslib
open scoped ENNReal

/-! ### RSA correctness for every `x < n` -/

theorem pow_one_add_mul_zmod {p : ℕ} (hp : p.Prime) (x m : ℕ) (hm : (p - 1) ∣ m) :
    ((x : ZMod p)) ^ (1 + m) = (x : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx : (x : ZMod p) = 0
  · rw [hx, zero_pow (by omega)]
  · obtain ⟨c, rfl⟩ := hm
    rw [pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

theorem pow_one_add_mul_modEq {p : ℕ} (hp : p.Prime) (x m : ℕ) (hm : (p - 1) ∣ m) :
    x ^ (1 + m) ≡ x [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  exact pow_one_add_mul_zmod hp x m hm

/-- **RSA correctness**: `(x^e mod n)^d mod n = x` for every `x < n = pq`. -/
theorem rsa_inv {p q e d x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d % ((p - 1) * (q - 1)) = 1) (hx : x < p * q) :
    (x ^ e % (p * q)) ^ d % (p * q) = x := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  set m := (p - 1) * (q - 1) * (e * d / ((p - 1) * (q - 1))) with hm
  have hed' : e * d = 1 + m := by
    have := Nat.div_add_mod (e * d) ((p - 1) * (q - 1))
    rw [hed] at this; rw [hm]; omega
  rw [← Nat.pow_mod, ← pow_mul, hed']
  have h1 : x ^ (1 + m) ≡ x [MOD p] :=
    pow_one_add_mul_modEq hp x m (Dvd.dvd.mul_right (dvd_mul_right _ _) _)
  have h2 : x ^ (1 + m) ≡ x [MOD q] :=
    pow_one_add_mul_modEq hq x m (Dvd.dvd.mul_right (dvd_mul_left _ _) _)
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  rw [h, Nat.mod_eq_of_lt hx]

/-! ### Rejection loops from coins drawn up front -/

section Scan

variable {α : Type} [DecidableEq α]

/-- Scan `T` blocks of `m` bits of `u`: the image under `f` of the first block whose image is in
`S`, or `none`. -/
def firstGood (m : ℕ) (f : List Bool → α) (S : Finset α) : ℕ → List Bool → Option α
  | 0, _ => none
  | T + 1, u => if f (u.take m) ∈ S then some (f (u.take m)) else firstGood m f S T (u.drop m)

/-- **The scan over `T · m` uniform bits is the rejection loop with `T` tries.** -/
theorem map_firstGood (m : ℕ) (f : List Bool → α) (S : Finset α) :
    ∀ T, (BitString.uniformList (m * T)).map (firstGood m f S T) =
      RSATDF.tryLoop ((BitString.uniformList m).map f) S T
  | 0 => by simp [firstGood, RSATDF.tryLoop_zero]
  | T + 1 => by
    rw [RSATDF.tryLoop_succ, ← map_firstGood m f S T, RSATDF.tryStep, Nat.mul_succ,
      Nat.add_comm (m * T) m]
    rw [← PMF.bind_pure_comp]
    have := BitString.uniformList_bind_split (α := Option α) m (m * T)
      (fun a b => if f a ∈ S then PMF.pure (some (f a)) else PMF.pure (firstGood m f S T b))
    have e1 : (fun tape => PMF.pure (firstGood m f S (T + 1) tape)) =
        (fun tape : List Bool => if f (tape.take m) ∈ S then PMF.pure (some (f (tape.take m)))
          else PMF.pure (firstGood m f S T (tape.drop m))) := by
      funext tape; simp only [firstGood]; split_ifs <;> rfl
    rw [show (PMF.pure ∘ firstGood m f S (T + 1)) =
      (fun tape => PMF.pure (firstGood m f S (T + 1) tape)) from rfl, e1, this, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_apply]
    split_ifs
    · rw [PMF.bind_const]
    · exact PMF.bind_pure_comp _ _

end Scan

/-! ### Uniform words -/

theorem map_val_uniformList' (t : ℕ) :
    (BitString.uniformList t).map Lattices.Algo.val =
      (Probability.PMF.uniformOfFintype (Fin (2 ^ t))).map Fin.val := by
  have hinj : Function.Injective fun r : Fin t → Bool => Lattices.Algo.val (List.ofFn r) := by
    intro r r' h
    exact List.ofFn_injective (Lattices.Algo.eq_of_val_eq (by simp) h)
  let e : (Fin t → Bool) ≃ Fin (2 ^ t) :=
    Equiv.ofBijective (fun r => ⟨Lattices.Algo.val (List.ofFn r), by
        simpa using Lattices.Algo.val_lt (List.ofFn r)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun r r' h => hinj (congrArg Fin.val h), by simp⟩)
  rw [BitString.uniformList, PMF.map_comp, ← Probability.PMF.uniformOfFintype_map_equiv e,
    PMF.map_comp]
  rfl

/-- `val` of `k` fair bits is uniform below `2^k`. -/
theorem uniformBelow_two_pow (k : ℕ) :
    (BitString.uniformList k).map Lattices.Algo.val = uniformBelow (2 ^ k) := by
  rw [map_val_uniformList']
  ext a
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [PMF.map_apply, uniformBelow, Cslib.Probability.PMF.uniformOfFinset_apply, max_eq_left hpos]
  by_cases ha : a < 2 ^ k
  · rw [tsum_eq_single (⟨a, ha⟩ : Fin (2 ^ k)) (fun b hb => by
      rw [if_neg]; intro h; exact hb (Fin.ext h.symm))]
    simp [ha, Probability.PMF.uniformOfFintype_apply]
  · rw [ENNReal.tsum_eq_zero.mpr (fun (b : Fin (2 ^ k)) => by
      rw [if_neg]; intro h; exact ha (h ▸ b.isLt))]
    simp [ha]

/-- The `ℓ`-bit candidates: `ℓ − 1` fair bits under a set top bit. -/
theorem primeCand_eq (ℓ : ℕ) :
    (BitString.uniformList (ℓ - 1)).map (fun u => 2 ^ (ℓ - 1) + Lattices.Algo.val u) =
      RSATDF.primeCand ℓ := by
  rw [RSATDF.primeCand, ← uniformBelow_two_pow, PMF.map_comp]
  rfl

/-! ### The support of the `x`-loop -/

theorem mem_support_tryLoop_some {β : Type} [DecidableEq β] (cand : PMF β) (S : Finset β)
    (T : ℕ) {c : β} (h : some c ∈ (RSATDF.tryLoop cand S T).support) : c ∈ S := by
  induction T with
  | zero => simp [RSATDF.tryLoop_zero] at h
  | succ T ih =>
    rw [RSATDF.tryLoop_succ, RSATDF.tryStep, PMF.mem_support_bind_iff] at h
    obtain ⟨c', -, hc'⟩ := h
    split_ifs at hc' with hs
    · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      exact hc' ▸ hs
    · exact ih hc'

theorem some_mem_support_tryLoop {β : Type} [DecidableEq β] (cand : PMF β) (S : Finset β)
    (T : ℕ) (hT : 1 ≤ T) {c : β} (hc : c ∈ S) (hcand : c ∈ cand.support) :
    some c ∈ (RSATDF.tryLoop cand S T).support := by
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [RSATDF.tryLoop_succ, RSATDF.tryStep, PMF.mem_support_bind_iff]
  exact ⟨c, hcand, by simp [hc]⟩

/-- **With at least one try, the `x`-loop can output every `x < n` (and only those).** -/
theorem mem_support_xLoop (rp : RSA.Params) (n T : ℕ) (hT : 1 ≤ T)
    (hn : n ≤ 2 ^ (2 * rp.primeBits)) (x : ℕ) :
    some x ∈ (RSATDF.xLoop rp n T).support ↔ x < n := by
  constructor
  · intro h; simpa using mem_support_tryLoop_some _ _ _ h
  · intro hx
    refine some_mem_support_tryLoop _ _ _ hT (by simpa using hx) ?_
    rw [PMF.mem_support_iff, uniformBelow, Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [show x < 2 ^ (2 * rp.primeBits) by omega]

end Foundations.RSATDF.MachineLemmas
