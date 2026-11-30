import Definitions.Def_Foundations_RSATDF_GenIter

/-!
# The RSA key generator machine: the rounds accept exactly the good primes

`Spec c ℓ W`: `P` decides primality of `ℓ`-bit words and `Q` decides coprimality (and inverts) on
`W`-bit words, as `RSATDF.PrimalityProg` and `RSATDF.InvModProg` provide.

* `a2w_eq`: the second input of `Q` built from the candidate `v` is `toBits W (v − v mod 2)`.
* `good_p`: a round of the `p`-scan (compared with the blank register) accepts the block `u₀` iff
  `2^{ℓ−1} + val u₀ ∈ goodPrimes ℓ e`; `good_q`: a round of the `q`-scan (compared with `p`)
  iff it is in `(goodPrimes ℓ e).erase p`. For a prime candidate `v ≥ 4`, `v − v mod 2 = v − 1`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

namespace Cfg

/-- The specifications of the called programs at `ℓ` and `W`. -/
structure Spec (c : Cfg) (ℓ W : ℕ) : Prop where
  wfP : c.P.WF
  cfP : c.P.CoinFree
  wfQ : c.Q.WF
  cfQ : c.Q.CoinFree
  runP : ∀ m, m < 2 ^ ℓ → Prog.run c.P (inputStore c.i0 (toBits ℓ m)) c.o = [decide (Nat.Prime m)]
  runQ : ∀ a N, a < 2 ^ W → N < 2 ^ W → 1 < N →
    Prog.run c.Q (c.inQ (toBits W a) (toBits W N)) c.f = [decide (Nat.Coprime a N)] ∧
      (Nat.Coprime a N →
        (Prog.run c.Q (c.inQ (toBits W a) (toBits W N)) c.oQ).length = W ∧
        val (Prog.run c.Q (c.inQ (toBits W a) (toBits W N)) c.oQ) * a % N = 1)

end Cfg

theorem toBits_pad {ℓ W v : ℕ} (hℓW : ℓ ≤ W) (hv : v < 2 ^ ℓ) :
    toBits ℓ v ++ List.replicate (W - ℓ) false = toBits W v := by
  have hl : (toBits ℓ v ++ List.replicate (W - ℓ) false).length = W := by simp; omega
  have hval : val (toBits ℓ v ++ List.replicate (W - ℓ) false) = v := by
    rw [val_append']
    have : val (List.replicate (W - ℓ) false) = 0 := by
      induction (W - ℓ) with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    rw [this, Nat.mul_zero, Nat.add_zero, val_toBits, Nat.mod_eq_of_lt hv]
  have hW : v < 2 ^ W := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hℓW)
  apply eq_of_val_eq (by simp [hl])
  rw [hval, val_toBits, Nat.mod_eq_of_lt hW]

theorem toBits_inj' {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    toBits W a = toBits W b ↔ a = b := by
  constructor
  · intro h
    have := congrArg val h
    rwa [val_toBits, val_toBits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem a2w_eq {ℓ W v : ℕ} (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W) (hv : v < 2 ^ ℓ) :
    Cfg.a2w ℓ W (toBits ℓ v) = toBits W (v - v % 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have h1 : false :: (toBits (k + 1) v).tail = toBits (k + 1) (v - v % 2) := by
    have e : v - v % 2 = 2 * (v / 2) := by have := Nat.div_add_mod v 2; omega
    rw [e]; simp [toBits, Nat.mul_div_cancel_left]
  rw [Cfg.a2w, List.cons_append, ← List.cons_append, h1]
  exact toBits_pad hℓW (by omega)

theorem two_pow_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 4 ≤ 2 ^ (ℓ - 1) := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem cand_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u0 : List Bool) (hu : u0.length = ℓ - 1) :
    2 ^ (ℓ - 1) + val u0 < 2 ^ ℓ := by
  have := val_lt u0
  rw [hu] at this
  have e : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simp [pow_succ, mul_comm]
  omega

theorem prime_odd_sub {v : ℕ} (hv : 4 ≤ v) (hp : v.Prime) : v - v % 2 = v - 1 := by
  have : v % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

namespace Cfg

variable {c : Cfg}

/-- The common part: `P`'s and `Q`'s answers on a candidate. -/
theorem good_iff {ℓ W e : ℕ} (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ) (hℓW : ℓ ≤ W) (he : e < 2 ^ W)
    (u0 : List Bool) (hu : u0.length = ℓ - 1) (cmp : List Bool) :
    c.good ℓ W (toBits W e) (u0 ++ [true]) cmp ↔
      (2 ^ (ℓ - 1) + val u0 ∈ RSA.goodPrimes ℓ e ∧ u0 ++ [true] ≠ cmp) := by
  set v := 2 ^ (ℓ - 1) + val u0 with hv
  have hlt : v < 2 ^ ℓ := cand_lt (by omega) u0 hu
  have h4 : 4 ≤ v := (two_pow_le hℓ).trans (Nat.le_add_right _ _)
  have hw : u0 ++ [true] = toBits ℓ v := cand_toBits (by omega) u0 hu
  have hN1 : 1 < v - v % 2 := by have := Nat.mod_lt v (show 2 > 0 by norm_num); omega
  have hNW : v - v % 2 < 2 ^ W :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hℓW))
  have hQ := (hs.runQ e (v - v % 2) he hNW hN1).1
  unfold good
  rw [hw, hs.runP v hlt, a2w_eq (by omega) hℓW hlt, hQ]
  simp only [hd_cons, decide_eq_true_eq]
  have hmem : v ∈ RSA.goodPrimes ℓ e ↔ v.Prime ∧ Nat.Coprime e (v - 1) := by
    unfold RSA.goodPrimes
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.le_add_right _ _, hlt⟩, h⟩⟩
  rw [hmem]
  constructor
  · rintro ⟨hp, hc, hne⟩
    exact ⟨⟨hp, by rwa [← prime_odd_sub h4 hp]⟩, hne⟩
  · rintro ⟨⟨hp, hc⟩, hne⟩
    exact ⟨hp, by rwa [prime_odd_sub h4 hp], hne⟩

/-- **The rounds of the `p`-scan accept exactly the good primes.** -/
theorem good_p {ℓ W e : ℕ} (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ) (hℓW : ℓ ≤ W) (he : e < 2 ^ W)
    (u0 : List Bool) (hu : u0.length = ℓ - 1) :
    c.good ℓ W (toBits W e) (u0 ++ [true]) [] ↔ 2 ^ (ℓ - 1) + val u0 ∈ RSA.goodPrimes ℓ e := by
  rw [good_iff hs hℓ hℓW he u0 hu]
  simp

/-- **The rounds of the `q`-scan accept exactly the good primes other than `p`.** -/
theorem good_q {ℓ W e p : ℕ} (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ) (hℓW : ℓ ≤ W) (he : e < 2 ^ W)
    (hp : p < 2 ^ ℓ) (u0 : List Bool) (hu : u0.length = ℓ - 1) :
    c.good ℓ W (toBits W e) (u0 ++ [true]) (toBits ℓ p) ↔
      2 ^ (ℓ - 1) + val u0 ∈ (RSA.goodPrimes ℓ e).erase p := by
  rw [good_iff hs hℓ hℓW he u0 hu, Finset.mem_erase, cand_toBits (by omega) u0 hu,
    Ne, toBits_inj' (cand_lt (by omega) u0 hu) hp]
  tauto

end Cfg

end Foundations.RSATDF.Gen
