import Definitions.Def_Foundations_TDF
import Definitions.Def_Foundations_RSA
import Definitions.Def_Foundations_NumberKit

/-!
# RSA as a trapdoor function scheme: the reduction to the RSA assumption, for every implementation

Boneh–Shoup (v0.6), Section 10.3 (p. 403–405): the RSA trapdoor permutation
`T_RSA = (G, F, I)`, `G` running `RSAGen(ℓ, e)`, `F(pk, x) = x^e mod n`, `I(sk, y) = y^d mod n`;
one-wayness of `T_RSA` *is* the RSA assumption (Definition 10.5): an inverter for `F` given
`(pk, y)` is an RSA attacker once its input is reformatted.

This file proves that reduction **for every implementation** of `Foundations.TDF` whose law of
`(pk, y, x)` is close to the RSA instance law, and gives the reformatting machine explicitly. The
machines of the scheme (prime generation, modular exponentiation) are not built here: their
existence is the theorem node `Foundations.RSATDF.machines_exist`.

## Encodings, aligned with the assumption

The RSA instance (`RSA.rsaWord`) is `encodeTuple [1^ℓ, e, n, y]` with `n`, `y` in exactly `2ℓ`
bits (`RSA.natWord`), and its solution `natWord (2ℓ) x`. In the scheme, `pk = natWord (2ℓ) n`,
`y = F(pk, x) = natWord (2ℓ) (x^e mod n)` and the preimage word is `natWord (2ℓ) x`
(`rsaTriples`). The TDF adversary's view is `encodeTuple [paramsWord λ, pk, y]`, so the reduction
drops the frames of `1^ℓ` and `e` (`headLen = 2ℓ + 2 · size e + 2` bits), writes the frame of
`paramsWord λ`, and copies the frames of `n` and `y` (`bodyLen = 8ℓ + 2` bits)
(`reformatter_run`). The attacker is `(reformatter λ ℓ e).andThen A`; its cost is at most
`F · cost A`, `F = reformatFactor` (`reformatFactor_eq`, about `2^43` at `ℓ = 1024`).

## The sampling mismatch, precisely

The RSA assumption draws `(p, q)` **uniformly among the ordered pairs of distinct `ℓ`-bit primes
with `gcd(e, p − 1) = gcd(e, q − 1) = 1`** (`RSA.modLaw`) and `x` uniformly in `Z_n`
(`RSA.uniformBelow`). The scheme's `G` and `Samp` are clocked fair-coin machines: every probability
they produce is a multiple of `2^{−T}` (`T` their clock), while `RSA.modLaw` gives each pair
probability `1 / (g (g − 1))`, `g = |goodPrimes ℓ e|`, which is not dyadic in general, and
`uniformBelow n` gives `1/n` with `n` odd. So **no implementation has exactly the assumption's
law**, and a reduction that assumed it would prove nothing about any implementation.

The fix used here needs no new assumption: the reduction is proved for the implementation's own
law, under the hypothesis that it is `Dominated` by the assumption's,

  `Pr_impl[(pk, y, x) = z] ≤ c · Pr_RSAGen[(pk, y, x) = z] + e(z)`,  `Σ_z e(z) ≤ δ`.

The standard rejection sampler satisfies it with `c = 1`: draw an `ℓ`-bit candidate (`ℓ − 1` fair
coins under a set top bit: exactly uniform on `[2^{ℓ−1}, 2^ℓ)`), keep it if it is a good prime
(an exact primality test), at most `T` tries; then the same for `q ≠ p`; then `x` by rejection
from `2ℓ`-bit words. Conditioned on no exhausted loop, the output is *exactly* `RSAGen`'s law,
and every outcome's probability is at most its `RSAGen` probability; the exhausted loops (which
output a fixed valid key, or `x = 0`) form the defect, of mass at most
`rsaFail ℓ e T = 2 (1 − (g − 1)/2^{ℓ−1})^T + (3/4)^T` (`n ≥ 2^{2ℓ−2}`, so a `2ℓ`-bit word is
below `n` with probability at least `1/4`). With a probabilistic primality test (Miller–Rabin,
`r` rounds) the accepted composites add at most `2 T 4^{−r}` to `δ`, and `c = 1` still holds on
the good outcomes. This is the content of the obligation `Foundations.RSATDF.machines_exist`.

An alternative fix, not taken: register an assumption "RSA over the sampler `S`" whose instance
law is the implementation's own (`Problem.search` of the sampler's law). It would make the
reduction exact but each sampler would need its own assumption and its own cryptanalysis; the
domination hypothesis reuses `RSAAssumption` and its security function.

## The theorem

`oneWay_of_dominated`: if `(primePairs ℓ e).Nonempty`, the law of `(pk, y, x)` in the one-wayness
game is `Dominated` by `rsaTriples` with `(c, δ)`, and the RSA assumption has `k` bits at
`(ℓ, e)`, then `T` is one-way with `λ` bits whenever `2^λ (c F + 2^k δ) ≤ 2^k`. With `c = 1`:
`λ ≤ k − log₂ (F + 2^k δ)`; `δ ≤ 2^{−k}` costs `T ≈ (k + 2) · 2^{ℓ−1} ln 2 / (g − 1)` tries,
`O(k ℓ)` by the prime number theorem. `spec_of_dominated` assembles the `Submission` for
`Foundations.TDF λ` over the registry `rsaRegistry` (the RSA assumption only).
-/

namespace Foundations

open SigabaNeo
open scoped ENNReal

namespace RSATDF

open NumberKit SigabaNeo.Tape Cslib Turing RSA

/-- The registry with the single assumption RSA (`RSAAssumption`). -/
noncomputable def rsaRegistry : Registry := Registry.of (Name := Unit) fun _ => RSAAssumption

/-- The premise "RSA has `k` bits at `(ℓ, e)`". -/
def rsaPremise (rp : RSA.Params) (k : ℕ) : Premise rsaRegistry := ⟨(), rp, k⟩

/-! ### The laws -/

/-- The modulus of a pair of primes. -/
def modOf (pq : ℕ × ℕ) : ℕ := pq.1 * pq.2

/-- The law of `(pk, y, x)` under `RSAGen(ℓ, e)`, `x ←R Z_n`: `pk = n`, `y = x^e mod n`, each in
`2ℓ` bits. -/
noncomputable def rsaTriples (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    PMF (List Bool × List Bool × List Bool) :=
  (modLaw rp h).bind fun pq => (uniformBelow (modOf pq)).map fun x =>
    (natWord (2 * rp.primeBits) (modOf pq), natWord (2 * rp.primeBits) (x ^ rp.e % modOf pq),
      natWord (2 * rp.primeBits) x)

/-- What an inverter's success depends on: the public key, the image and the preimage. -/
def obs (t : TDF.Instance) : List Bool × List Bool × List Bool := (t.pk, t.y, t.x)

theorem length_natWord (W v : ℕ) : (natWord W v).length = W := by simp [natWord]

/-! ### The reformatting machine -/

/-- The constant prefix of the view: the frame of the scheme's parameters `(1^λ)`. -/
def prefixWord (tp : TDF.Params) : List Bool := MultiTapeTM.frame (TDF.paramsWord tp)

/-- The bits of the frames of `1^ℓ` and `e` in an RSA instance. -/
def headLen (rp : RSA.Params) : ℕ := (2 * rp.primeBits + 1) + (2 * rp.e.size + 1)

/-- The bits of the frames of `n` and `y`. -/
def bodyLen (rp : RSA.Params) : ℕ := (2 * (2 * rp.primeBits) + 1) + (2 * (2 * rp.primeBits) + 1)

/-- The reformatting program: drop the frames of `1^ℓ` and `e`, write `frame (1^λ)`, copy the
frames of `n` and `y`. -/
def rsaProg (tp : TDF.Params) (rp : RSA.Params) : Prog 2 :=
  .seq (dropN 0 (headLen rp)) <| .seq (emitW 1 (prefixWord tp)) (moveN 1 0 (bodyLen rp))

/-- The number of primitives of `rsaProg`. -/
def rsaPrims (tp : TDF.Params) (rp : RSA.Params) : ℕ :=
  (headLen rp + 1) + (((prefixWord tp).length + 1) + (2 * bodyLen rp + 1))

theorem pb_rsaProg (tp : TDF.Params) (rp : RSA.Params) : PB (rsaProg tp rp) (rsaPrims tp rp) :=
  (pb_dropN 0 _).seq ((pb_emitW 1 _).seq (pb_moveN 1 0 _))

theorem wf_rsaProg (tp : TDF.Params) (rp : RSA.Params) : (rsaProg tp rp).WF :=
  ⟨wf_dropN _ _, wf_emitW _ _, wf_moveN _ _ _⟩

theorem coinFree_rsaProg (tp : TDF.Params) (rp : RSA.Params) : (rsaProg tp rp).CoinFree := by
  simp only [rsaProg, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_dropN _ _, coinFree_emitW _ _, coinFree_moveN _ _ _⟩

theorem rsaWord_eq (rp : RSA.Params) (n y : ℕ) :
    rsaWord rp n y = (MultiTapeTM.frame (unary rp.primeBits) ++
      MultiTapeTM.frame (natWord rp.e.size rp.e)) ++
      (MultiTapeTM.frame (natWord (2 * rp.primeBits) n) ++
        MultiTapeTM.frame (natWord (2 * rp.primeBits) y)) := by
  simp [rsaWord, paramsWords, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_assoc]

theorem length_head (rp : RSA.Params) :
    (MultiTapeTM.frame (unary rp.primeBits) ++ MultiTapeTM.frame (natWord rp.e.size rp.e)).length =
      headLen rp := by
  simp [Prog.length_frame, unary, length_natWord, headLen]

theorem length_body (rp : RSA.Params) (n y : ℕ) :
    (MultiTapeTM.frame (natWord (2 * rp.primeBits) n) ++
      MultiTapeTM.frame (natWord (2 * rp.primeBits) y)).length = bodyLen rp := by
  simp [Prog.length_frame, length_natWord, bodyLen]

/-- The run of `rsaProg` on an RSA instance: the TDF adversary's view. -/
theorem run_rsaProg (tp : TDF.Params) (rp : RSA.Params) (n y : ℕ) :
    Prog.run (rsaProg tp rp) (inputStore 0 (rsaWord rp n y)) 1 =
      encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
        natWord (2 * rp.primeBits) y] := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  set s0 := inputStore (0 : Fin 2) (rsaWord rp n y) with hs0
  have a0 : s0 0 = rsaWord rp n y := by simp [hs0, inputStore]
  have a1 : s0 1 = [] := by simp [hs0, inputStore, h01]
  simp only [rsaProg, Prog.run_seq]
  rw [run_dropN 0 (headLen rp) s0]
  set s1 := Function.update s0 0 ((s0 0).drop (headLen rp)) with hs1
  have b0 : s1 0 = MultiTapeTM.frame (natWord (2 * rp.primeBits) n) ++
      MultiTapeTM.frame (natWord (2 * rp.primeBits) y) := by
    rw [hs1, Function.update_self, a0, rsaWord_eq, List.drop_left' (length_head rp)]
  have b1 : s1 1 = [] := by rw [hs1, Function.update_of_ne h01, a1]
  rw [run_emitW 1 (prefixWord tp) s1]
  set s2 := Function.update s1 1 (s1 1 ++ prefixWord tp) with hs2
  have c0 : s2 0 = s1 0 := by rw [hs2, Function.update_of_ne h01.symm]
  rw [run_moveN h01 (bodyLen rp) s2]
  simp only [Function.update_of_ne h01, Function.update_self, c0]
  rw [hs2, Function.update_self, b1, b0, List.take_of_length_le (le_of_eq (length_body rp n y))]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, prefixWord, List.append_assoc]

/-- The length of an RSA instance. -/
def inLen (rp : RSA.Params) : ℕ := headLen rp + bodyLen rp

/-- The reformatting machine, clocked for RSA instances. -/
noncomputable def reformatter (tp : TDF.Params) (rp : RSA.Params) : Machine :=
  progMachine (rsaProg tp rp) (inLen rp) (rsaPrims tp rp)

/-- **The reformatting machine** turns an RSA instance into the inverter's view. -/
theorem reformatter_run (tp : TDF.Params) (rp : RSA.Params) (n y : ℕ) :
    (reformatter tp rp).run (rsaWord rp n y) =
      PMF.pure (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
        natWord (2 * rp.primeBits) y]) := by
  rw [reformatter, run_progMachine _ (wf_rsaProg tp rp) (coinFree_rsaProg tp rp) (pb_rsaProg tp rp)
    _ (by rw [rsaWord_eq, List.length_append, length_head, length_body, inLen]),
    run_rsaProg]

/-- The cost factor of composing the reformatter in front of an inverter. -/
noncomputable def reformatFactor (tp : TDF.Params) (rp : RSA.Params) : ℕ :=
  (reformatter tp rp).andThenFactor

theorem length_prefixWord (tp : TDF.Params) : (prefixWord tp).length = 4 * tp.secBits + 3 := by
  simp [prefixWord, TDF.paramsWord, Prog.length_frame, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil, unary]
  ring

theorem size_rsaProg (tp : TDF.Params) (rp : RSA.Params) :
    (rsaProg tp rp).size =
      36 * headLen rp + 60 * (4 * tp.secBits + 3) + 96 * bodyLen rp + 108 := by
  simp only [rsaProg, Prog.size, size_emitW, size_dropN, size_moveN, length_prefixWord]
  ring

/-- **The composition factor in closed form**: with `T = progClock (inLen) (rsaPrims)` the
reformatter's clock and `S = size + 4` its states,
`F = 243 (T + 2S + 11)(24 + size(T + 2S + 11)) + 4T + 10`. -/
theorem reformatFactor_eq (tp : TDF.Params) (rp : RSA.Params) :
    reformatFactor tp rp =
      let T := progClock (inLen rp) (rsaPrims tp rp)
      let S := 36 * headLen rp + 60 * (4 * tp.secBits + 3) + 96 * bodyLen rp + 112
      243 * (T + 2 * S + 11) * (24 + Nat.size (T + 2 * S + 11)) + 4 * T + 10 := by
  rw [reformatFactor, reformatter, andThenFactor_progMachine, size_rsaProg]
  ring_nf

/-- **The RSA attacker** built from an inverter. -/
noncomputable def attacker (tp : TDF.Params) (rp : RSA.Params) (A : Machine) : Machine :=
  (reformatter tp rp).andThen A

theorem attacker_run (tp : TDF.Params) (rp : RSA.Params) (A : Machine) (n y : ℕ) :
    (attacker tp rp A).run (rsaWord rp n y) =
      A.run (encodeTuple [TDF.paramsWord tp, natWord (2 * rp.primeBits) n,
        natWord (2 * rp.primeBits) y]) := by
  rw [attacker, Machine.run_andThen, reformatter_run, PMF.pure_bind]

theorem attacker_cost (tp : TDF.Params) (rp : RSA.Params) (A : Machine) :
    (attacker tp rp A).cost ≤ reformatFactor tp rp * A.cost :=
  Machine.cost_andThen_le_first _ _

/-! ### The reduction -/

/-- The inverter's success, as an expectation over `(pk, y, x)`. -/
theorem owAdv_eq (tp : TDF.Params) (impl : Impl TDF.sig) (A : Machine) :
    TDF.owAdv tp impl A =
      (∑' z, ((TDF.draw tp impl).map obs) z *
        A.run (encodeTuple [TDF.paramsWord tp, z.1, z.2.1]) z.2.2).toReal := by
  rw [TDF.owAdv, TDF.powAdv, TDF.powGame, prob_bind_eq, tsum_map_mul]
  congr 1
  refine tsum_congr fun t => ?_
  rw [show (fun z => (z, id t.x)) = (fun z => (z, t.x)) from rfl, toOuterMeasure_map_guess]
  rfl

/-- The RSA attacker's success, as an expectation over `(pk, y, x)` under `RSAGen`. -/
theorem gain_attacker (tp : TDF.Params) (rp : RSA.Params)
    (h : (primePairs rp.primeBits rp.e).Nonempty) (A : Machine) :
    (RSAAssumption.problem rp).gain (attacker tp rp A) =
      (∑' z, rsaTriples rp h z *
        A.run (encodeTuple [TDF.paramsWord tp, z.1, z.2.1]) z.2.2).toReal := by
  show (attacker tp rp A).solveProb (rsaInstances rp) = _
  rw [solveProb_eq, rsaInstances, dif_pos h]
  congr 1
  rw [rsaTriples, tsum_bind_mul, tsum_bind_mul]
  refine tsum_congr fun pq => ?_
  congr 1
  rw [tsum_map_mul, tsum_map_mul]
  refine tsum_congr fun x => ?_
  congr 1
  rw [PMF.toOuterMeasure_apply_singleton, attacker_run]
  rfl

/-- **One-wayness from the RSA assumption**, for every implementation whose law of `(pk, y, x)`
is dominated by `c` times the `RSAGen` law up to a defect `δ`: with `F = reformatFactor`, `λ` bits
whenever `2^λ (c F + 2^k δ) ≤ 2^k`. -/
theorem oneWay_of_dominated (tp : TDF.Params) (rp : RSA.Params)
    (h : (primePairs rp.primeBits rp.e).Nonempty) (impl : Impl TDF.sig) {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hdom : Dominated ((TDF.draw tp impl).map obs) (rsaTriples rp h) c δ) {k : ℕ}
    (hk : RSAAssumption.HardAt rp k)
    (hpar : (2 : ℝ) ^ tp.secBits * (c * reformatFactor tp rp + 2 ^ k * δ) ≤ 2 ^ k) :
    TDF.OneWay tp impl := by
  intro A
  set f : List Bool × List Bool × List Bool → ℝ≥0∞ :=
    fun z => A.run (encodeTuple [TDF.paramsWord tp, z.1, z.2.1]) z.2.2 with hf
  have hf1 : ∀ z, f z ≤ 1 := fun z => PMF.coe_le_one _ _
  have hsum : ∑' z, rsaTriples rp h z * f z ≤ 1 :=
    (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right' (hf1 z)).trans_eq (PMF.tsum_coe _)
  have hfin : ∑' z, rsaTriples rp h z * f z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  have hle := tsum_mul_le_of_dominated hdom f hf1
  have hadv : TDF.owAdv tp impl A ≤
      c * (RSAAssumption.problem rp).gain (attacker tp rp A) + δ := by
    rw [owAdv_eq, gain_attacker tp rp h]
    have hR : ENNReal.ofReal c * ∑' z, rsaTriples rp h z * f z + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, ENNReal.ofReal_ne_top⟩
    refine (ENNReal.toReal_mono hR hle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hδ]
  exact winBits_of_reduction hc hδ (Machine.one_le_cost A) hadv (attacker_cost tp rp A) (hk _)
    hpar

/-! ### The failure probability of the rejection sampler, and submissions -/

/-- The defect of the rejection sampler with `T` tries per loop (see the module docstring):
`2 (1 − (g − 1)/2^{ℓ−1})^T + (3/4)^T`, `g = |goodPrimes ℓ e|`. -/
noncomputable def rsaFail (rp : RSA.Params) (T : ℕ) : ℝ :=
  2 * (1 - (((goodPrimes rp.primeBits rp.e).card : ℝ) - 1) / 2 ^ (rp.primeBits - 1)) ^ T +
    (3 / 4 : ℝ) ^ T

/-- A submission for `Foundations.TDF tp` with the implementation `impl`, the cost bound `N`, no
premise for correctness and the premise `(RSA, (ℓ, e), k)` for one-wayness. -/
noncomputable def submission (tp : TDF.Params) (rp : RSA.Params) (impl : Impl TDF.sig)
    (N k : ℕ) : Submission (Foundations.TDF tp) rsaRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [rsaPremise rp k]
  N := N

/-- **`Spec` for every correct implementation with a dominated law**: one-way with `λ` bits when
RSA has `k` bits at `(ℓ, e)` and `2^λ (c F + 2^k δ) ≤ 2^k`. -/
theorem spec_of_dominated (tp : TDF.Params) (rp : RSA.Params)
    (h : (primePairs rp.primeBits rp.e).Nonempty) (impl : Impl TDF.sig) (N k : ℕ) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hcorr : TDF.Correct tp impl)
    (hdom : Dominated ((TDF.draw tp impl).map obs) (rsaTriples rp h) c δ)
    (hcost : TDF.cost impl ≤ N)
    (hpar : (2 : ℝ) ^ tp.secBits * (c * reformatFactor tp rp + 2 ^ k * δ) ≤ 2 ^ k) :
    Spec (Foundations.TDF tp) rsaRegistry (submission tp rp impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then TDF.Correct tp impl else TDF.OneWay tp impl)
  split_ifs with h0
  · exact hcorr
  · have hd : rsaPremise rp k ∈ (submission tp rp impl N k).deps i := by
      simp [submission, h0]
    have hk : RSAAssumption.HardAt rp k := hi (rsaPremise rp k) hd
    exact oneWay_of_dominated tp rp h impl hc hδ hdom hk hpar

/-- At most `2^{ℓ−1}` numbers are good primes of `ℓ` bits. -/
theorem card_goodPrimes_le (rp : RSA.Params) (hℓ : 1 ≤ rp.primeBits) :
    ((goodPrimes rp.primeBits rp.e).card : ℝ) ≤ 2 ^ (rp.primeBits - 1) := by
  have h1 : (goodPrimes rp.primeBits rp.e).card ≤ 2 ^ rp.primeBits - 2 ^ (rp.primeBits - 1) := by
    unfold goodPrimes
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
  have h2 : 2 ^ rp.primeBits - 2 ^ (rp.primeBits - 1) = 2 ^ (rp.primeBits - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, rp.primeBits = m + 1 := ⟨rp.primeBits - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    omega
  rw [h2] at h1
  exact_mod_cast h1

/-- The defect is nonnegative. -/
theorem rsaFail_nonneg (rp : RSA.Params) (hℓ : 1 ≤ rp.primeBits) (T : ℕ) : 0 ≤ rsaFail rp T := by
  unfold rsaFail
  have hg := card_goodPrimes_le rp hℓ
  have hM : (0 : ℝ) < 2 ^ (rp.primeBits - 1) := by positivity
  have : (((goodPrimes rp.primeBits rp.e).card : ℝ) - 1) / 2 ^ (rp.primeBits - 1) ≤ 1 := by
    rw [div_le_one hM]; linarith
  have : 0 ≤ 1 - (((goodPrimes rp.primeBits rp.e).card : ℝ) - 1) / 2 ^ (rp.primeBits - 1) := by
    linarith
  positivity

end RSATDF

end Foundations
