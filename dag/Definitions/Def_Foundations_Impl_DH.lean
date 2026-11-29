import Definitions.Def_Foundations_KeyExchange
import Definitions.Def_Foundations_DLog
import Definitions.Def_Foundations_NumberKit

/-!
# Diffie–Hellman key exchange: the reduction to CDH, for every implementation

Boneh–Shoup (v0.6), Section 10.4: the Diffie–Hellman protocol (Fig. 10.2, p. 408) over the
order-`q` subgroup `⟨g⟩` of `Z_p^*`: Alice draws `α ←R Z_q` and sends `u = g^α`, Bob draws
`β ←R Z_q` and sends `v = g^β`, both hold `w = g^{αβ}`. "The protocol is secure if and only if"
CDH holds (p. 408, the "if" direction is proved here): an eavesdropper that sees `(g^α, g^β)` and
outputs `g^{αβ}` *is* a CDH attacker once its input is reformatted.

This file proves that reduction **for every implementation** of `Foundations.AnonKeyExchange`
whose transcript-and-key law is close to the CDH triple, and gives the reformatting machine
explicitly. The machines of the protocol itself (modular exponentiation) are not built here: their
existence with polynomial cost is the theorem node `Foundations.DH.machines_exist`.

## Encodings, aligned with the assumption

The group is a `DLog.ZpParams` `P = (p, q, g)`; an element `g^α` is the word `P.elt α`, the
`w = ⌊log₂ p⌋ + 1` low bits of `g^α mod p`, least significant first (`Def_Foundations_DLog_Group`).
The CDH instance is the concatenation `P.elt α ++ P.elt β` (no frames) and its solution
`P.elt (α β mod q)`. In the protocol, `m₁ = P.elt α`, `m₂ = P.elt β` and the key
`k_A = P.elt (α β mod q)` (`Laws`): **the key exchange's key is exactly the CDH solution word**,
`w` bits. (`AnonKeyExchange` leaves keys as words of the implementation's choice; any other key
encoding would need a decoding step in the reduction.)

## The reformatting machine

The eavesdropper's view is `encodeTuple [paramsWord p, m₁, m₂]`
(`KeyExchange.view`). `reformatter P p` maps `P.elt α ++ P.elt β` to
`encodeTuple [paramsWord p, P.elt α, P.elt β]` (`reformatter_run`): it writes the constant
`frame (paramsWord p)`, then frames the first and the second half of its input. It is the
straight-line program `dhProg` on two tapes with `dhPrims P p = |frame pw| + 6 w + 7` primitives,
compiled with `NumberKit.progMachine`. The CDH attacker built from an eavesdropper `A` is
`(reformatter P p).andThen A` (`SigabaNeoStd.Machines.Compose`), whose law is `A` on the
reformatted input (`Machine.run_andThen`) and whose cost is at most `F · cost A` with
`F = reformatFactor P p = (reformatter P p).andThenFactor` (`Machine.cost_andThen_le_first`).

The overhead is **multiplicative**, not additive: the composed machine's transition table has a
row for every symbol combination of the tapes of both machines and the unary clock of the first
(`Compose.Cost`). This is the price of composition in this machine model; with
`T = progClock (2w) (dhPrims P p)` the clock of the reformatter and `S` its states,
`F = 243 (T + 2S + 11)(24 + size(T + 2S + 11)) + 4T + 10` (`reformatFactor_eq`), about `2^42.5` at
`w = 2048` (`λ = κ = 128`).

## The theorem

`eavesdropSecure_of_dominated`: if the law of `(m₁, m₂, k_A)` in one execution is
`Dominated` by `c` times the CDH triple law `(g^α, g^β, g^{αβ})`, `α, β ←R Z_q`, up to a defect of
mass `δ`, and CDH has `k` bits at `P` (`DLog.cdh.HardAt P k`), then the protocol is secure against
an eavesdropper with `λ` bits whenever

  `2^λ · (c · F + 2^k · δ) ≤ 2^k`,  i.e.  `λ ≤ k − log₂ (c F + 2^k δ)`.

`Laws P p impl D st` are the output laws of the protocol with the exponents drawn from `D`.
A clocked fair-coin machine cannot draw `α ←R Z_q` exactly (its probabilities are dyadic), so `D` is
the implementation's sampler; with `D = expSampler q t` (`t` coins, reduce mod `q`) the law is
dominated with `c = (1 + q/2^t)²`, `δ = 0` (`dominated_of_laws`, `NumberKit.expSampler_le`).
Correctness holds with probability `1` (`correct_of_laws`). `spec_of_laws` assembles a
`Submission` for `AnonKeyExchange p` over the registry `cdhRegistry` (CDH in `Z_p^*` only) with the
premise `(cdh, P, k)` for the security proposition and none for correctness.
-/

namespace Foundations

open SigabaNeo
open scoped ENNReal

namespace DH

open DLog NumberKit SigabaNeo.Tape Cslib Turing

/-- The registry with the single assumption CDH in `Z_p^*` (`DLog.cdh`). -/
noncomputable def cdhRegistry : Registry := Registry.of (Name := Unit) fun _ => DLog.cdh

/-- The premise "CDH has `k` bits at `P`". -/
def cdhPremise (P : ZpParams) (k : ℕ) : Premise cdhRegistry := ⟨(), P, k⟩

/-! ### The laws -/

/-- The law of the CDH triple `(g^α, g^β, g^{αβ})`, `α, β ←R Z_q`. -/
noncomputable def cdhTriples (P : ZpParams) : PMF (List Bool × List Bool × List Bool) :=
  (uniformZ P.q).bind fun α => (uniformZ P.q).map fun β => (P.elt α, P.elt β, P.elt (α * β % P.q))

/-- What an eavesdropper's success depends on: the transcript and Alice's key. -/
def obs (e : KeyExchange.Execution) : List Bool × List Bool × List Bool := (e.m1, e.m2, e.kA)

theorem expLaw_eq (P : ZpParams) : P.desc.expLaw = uniformZ P.q := rfl

theorem length_elt (P : ZpParams) (α : ℕ) : (P.elt α).length = P.width := by
  simp [ZpParams.elt, bitsLE]

/-! ### The reformatting machine -/

/-- The constant prefix of the view: the frame of the protocol parameters. -/
def prefixWord (p : KeyExchange.Params) : List Bool := MultiTapeTM.frame (KeyExchange.paramsWord p)

/-- The reformatting program (input on tape `0`, output on tape `1`): write `frame pw`, frame the
first `w` input bits, then the next `w`. -/
def dhProg (P : ZpParams) (p : KeyExchange.Params) : Prog 2 :=
  .seq (emitW 1 (prefixWord p)) <|
  .seq (frameMoveN 1 0 P.width) <|
  .seq (emitW 1 [false]) <|
  .seq (frameMoveN 1 0 P.width) (emitW 1 [false])

/-- The number of primitives of `dhProg`. -/
def dhPrims (P : ZpParams) (p : KeyExchange.Params) : ℕ :=
  ((prefixWord p).length + 1) + ((3 * P.width + 1) + (2 + ((3 * P.width + 1) + 2)))

theorem pb_dhProg (P : ZpParams) (p : KeyExchange.Params) : PB (dhProg P p) (dhPrims P p) :=
  (pb_emitW 1 _).seq ((pb_frameMoveN 1 0 _).seq ((pb_emitW 1 [false]).seq
    ((pb_frameMoveN 1 0 _).seq (pb_emitW 1 [false]))))

theorem wf_dhProg (P : ZpParams) (p : KeyExchange.Params) : (dhProg P p).WF :=
  ⟨wf_emitW _ _, wf_frameMoveN _ _ _, wf_emitW _ _, wf_frameMoveN _ _ _, wf_emitW _ _⟩

theorem coinFree_dhProg (P : ZpParams) (p : KeyExchange.Params) : (dhProg P p).CoinFree := by
  simp only [dhProg, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_emitW _ _, coinFree_frameMoveN _ _ _, coinFree_emitW _ _,
    coinFree_frameMoveN _ _ _, coinFree_emitW _ _⟩

/-- The run of `dhProg` on `u ++ v` with `|u| = |v| = w`: `encodeTuple [pw, u, v]`. -/
theorem run_dhProg (P : ZpParams) (p : KeyExchange.Params) (u v : List Bool)
    (hu : u.length = P.width) (hv : v.length = P.width) :
    Prog.run (dhProg P p) (inputStore 0 (u ++ v)) 1 =
      encodeTuple [KeyExchange.paramsWord p, u, v] := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  set s0 := inputStore (0 : Fin 2) (u ++ v) with hs0
  have a0 : s0 0 = u ++ v := by simp [hs0, inputStore]
  have a1 : s0 1 = [] := by simp [hs0, inputStore, h01]
  simp only [dhProg, Prog.run_seq]
  rw [run_emitW 1 (prefixWord p) s0]
  set s1 := Function.update s0 1 (s0 1 ++ prefixWord p) with hs1
  have b0 : s1 0 = u ++ v := by rw [hs1, Function.update_of_ne h01.symm, a0]
  rw [run_frameMoveN h01 P.width s1 (by rw [b0, List.length_append]; omega)]
  set s2 := Function.update (Function.update s1 1 (s1 1 ++ frameBody ((s1 0).take P.width))) 0
    ((s1 0).drop P.width) with hs2
  have c0 : s2 0 = v := by
    rw [hs2, Function.update_self, b0, ← hu, List.drop_left]
  rw [run_emitW 1 [false] s2]
  set s3 := Function.update s2 1 (s2 1 ++ [false]) with hs3
  have d0 : s3 0 = v := by rw [hs3, Function.update_of_ne h01.symm, c0]
  rw [run_frameMoveN h01 P.width s3 (by rw [d0]; omega), run_emitW]
  have e1 : s3 1 = prefixWord p ++ frameBody u ++ [false] := by
    rw [hs3, Function.update_self, hs2, Function.update_of_ne h01, Function.update_self, b0,
      List.take_left' hu, hs1, Function.update_self, a1, List.nil_append]
  simp only [Function.update_self, Function.update_of_ne h01, d0, e1,
    List.take_of_length_le (le_of_eq hv)]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, frame_eq, prefixWord, List.append_assoc]

/-- The clock bound of the reformatter is for inputs of `2 w` bits. -/
noncomputable def reformatter (P : ZpParams) (p : KeyExchange.Params) : Machine :=
  progMachine (dhProg P p) (2 * P.width) (dhPrims P p)

/-- **The reformatting machine** turns a CDH instance into the eavesdropper's view. -/
theorem reformatter_run (P : ZpParams) (p : KeyExchange.Params) (α β : ℕ) :
    (reformatter P p).run (P.elt α ++ P.elt β) =
      PMF.pure (encodeTuple [KeyExchange.paramsWord p, P.elt α, P.elt β]) := by
  rw [reformatter, run_progMachine _ (wf_dhProg P p) (coinFree_dhProg P p) (pb_dhProg P p) _
    (by simp [length_elt]; omega), run_dhProg P p _ _ (length_elt P α) (length_elt P β)]

/-- The cost factor of composing the reformatter in front of an eavesdropper. -/
noncomputable def reformatFactor (P : ZpParams) (p : KeyExchange.Params) : ℕ :=
  (reformatter P p).andThenFactor

theorem length_prefixWord (p : KeyExchange.Params) :
    (prefixWord p).length = 4 * p.secBits + 4 * p.corrBits + 5 := by
  simp [prefixWord, KeyExchange.paramsWord, Prog.length_frame, Prog.encodeTuple_cons,
    Prog.encodeTuple_nil, unary]
  ring

theorem dhPrims_eq (P : ZpParams) (p : KeyExchange.Params) :
    dhPrims P p = 4 * p.secBits + 4 * p.corrBits + 6 * P.width + 12 := by
  rw [dhPrims, length_prefixWord]; ring

theorem size_dhProg (P : ZpParams) (p : KeyExchange.Params) :
    (dhProg P p).size = 240 * p.secBits + 240 * p.corrBits + 312 * P.width + 600 := by
  simp only [dhProg, Prog.size, size_emitW, size_frameMoveN, length_prefixWord,
    List.length_singleton]
  ring

/-- **The composition factor in closed form**: with `T` the reformatter's clock and
`S = 240 λ + 240 κ + 312 w + 604` its states,
`F = 243 (T + 2S + 11)(24 + size(T + 2S + 11)) + 4T + 10`. -/
theorem reformatFactor_eq (P : ZpParams) (p : KeyExchange.Params) :
    reformatFactor P p =
      let T := progClock (2 * P.width) (4 * p.secBits + 4 * p.corrBits + 6 * P.width + 12)
      let S := 240 * p.secBits + 240 * p.corrBits + 312 * P.width + 604
      243 * (T + 2 * S + 11) * (24 + Nat.size (T + 2 * S + 11)) + 4 * T + 10 := by
  rw [reformatFactor, reformatter, andThenFactor_progMachine, size_dhProg, dhPrims_eq]
  ring_nf

/-- **The CDH attacker** built from an eavesdropper. -/
noncomputable def attacker (P : ZpParams) (p : KeyExchange.Params) (A : Machine) : Machine :=
  (reformatter P p).andThen A

theorem attacker_run (P : ZpParams) (p : KeyExchange.Params) (A : Machine) (α β : ℕ) :
    (attacker P p A).run (P.elt α ++ P.elt β) =
      A.run (encodeTuple [KeyExchange.paramsWord p, P.elt α, P.elt β]) := by
  rw [attacker, Machine.run_andThen, reformatter_run, PMF.pure_bind]

theorem attacker_cost (P : ZpParams) (p : KeyExchange.Params) (A : Machine) :
    (attacker P p A).cost ≤ reformatFactor P p * A.cost :=
  Machine.cost_andThen_le_first _ _

/-! ### The reduction -/

/-- The eavesdropper's success, as an expectation over `(m₁, m₂, k_A)`. -/
theorem advantage_eq (p : KeyExchange.Params) (impl : Impl KeyExchange.sig) (A : Machine) :
    KeyExchange.advantage p impl A =
      (∑' z, ((KeyExchange.execute p impl).map obs) z *
        A.run (encodeTuple [KeyExchange.paramsWord p, z.1, z.2.1]) z.2.2).toReal := by
  rw [KeyExchange.advantage, KeyExchange.keGame, prob_bind_eq, tsum_map_mul]
  congr 1
  refine tsum_congr fun e => ?_
  rw [toOuterMeasure_map_guess]
  rfl

/-- The CDH attacker's success, as an expectation over the CDH triple. -/
theorem gain_attacker (P : ZpParams) (p : KeyExchange.Params) (A : Machine) :
    (DLog.cdh.problem P).gain (attacker P p A) =
      (∑' z, cdhTriples P z * A.run (encodeTuple [KeyExchange.paramsWord p, z.1, z.2.1]) z.2.2).toReal := by
  change (attacker P p A).solveProb ((uniformZ P.q).bind fun α => (uniformZ P.q).bind fun β =>
    PMF.pure (P.elt α ++ P.elt β, ({P.elt (α * β % P.q)} : Set (List Bool)))) = _
  rw [solveProb_eq]
  congr 1
  rw [cdhTriples, tsum_bind_mul, tsum_bind_mul]
  refine tsum_congr fun α => ?_
  congr 1
  rw [tsum_bind_mul, tsum_map_mul]
  refine tsum_congr fun β => ?_
  congr 1
  rw [tsum_eq_single ((P.elt α ++ P.elt β, {P.elt (α * β % P.q)}) :
      List Bool × Set (List Bool)) (fun z hz => by simp [PMF.pure_apply, hz])]
  simp only [PMF.pure_apply, if_true, one_mul, PMF.toOuterMeasure_apply_singleton]
  rw [attacker_run]

/-- **Security against an eavesdropper from CDH**, for every implementation whose law of
`(m₁, m₂, k_A)` is dominated by `c` times the CDH triple law up to a defect `δ`: with
`F = reformatFactor P p`, `λ` bits whenever `2^λ (c F + 2^k δ) ≤ 2^k`. -/
theorem eavesdropSecure_of_dominated (P : ZpParams) (p : KeyExchange.Params)
    (impl : Impl KeyExchange.sig) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hdom : Dominated ((KeyExchange.execute p impl).map obs) (cdhTriples P) c δ) {k : ℕ}
    (hk : DLog.cdh.HardAt P k)
    (hpar : (2 : ℝ) ^ p.secBits * (c * reformatFactor P p + 2 ^ k * δ) ≤ 2 ^ k) :
    KeyExchange.EavesdropSecure p impl := by
  intro A
  set f : List Bool × List Bool × List Bool → ℝ≥0∞ :=
    fun z => A.run (encodeTuple [KeyExchange.paramsWord p, z.1, z.2.1]) z.2.2 with hf
  have hf1 : ∀ z, f z ≤ 1 := fun z => PMF.coe_le_one _ _
  have hsum : ∑' z, cdhTriples P z * f z ≤ 1 :=
    (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right' (hf1 z)).trans_eq (PMF.tsum_coe _)
  have hfin : ∑' z, cdhTriples P z * f z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  have hle := tsum_mul_le_of_dominated hdom f hf1
  have hadv : KeyExchange.advantage p impl A ≤
      c * (DLog.cdh.problem P).gain (attacker P p A) + δ := by
    rw [advantage_eq, gain_attacker]
    have hR : ENNReal.ofReal c * ∑' z, cdhTriples P z * f z + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, ENNReal.ofReal_ne_top⟩
    refine (ENNReal.toReal_mono hR hle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hδ]
  exact winBits_of_reduction hc hδ (Machine.one_le_cost A) hadv (attacker_cost P p A) (hk _) hpar

/-! ### Implementations with the Diffie–Hellman laws -/

/-- **The output laws of a Diffie–Hellman implementation** with the exponent sampler `D` and
Alice's state encoding `st`: `A₁` outputs `(g^α, st α)` for `α ← D`; on `m₁ = g^α` Bob outputs
`(g^β, g^{αβ})` for `β ← D`; on `(st α, g^β)` `A₂` outputs `g^{αβ}`. Exponents are reduced mod
`q` in the key, as in the CDH solution word. -/
structure Laws (P : ZpParams) (p : KeyExchange.Params) (impl : Impl KeyExchange.sig) (D : PMF ℕ)
    (st : ℕ → List Bool) : Prop where
  alice1 : out2 impl KeyExchange.Alg.alice1 (KeyExchange.paramsWord p) [] =
    D.map fun α => (P.elt α, st α)
  bob : ∀ α ∈ D.support, out2 impl KeyExchange.Alg.bob (KeyExchange.paramsWord p) [P.elt α] =
    D.map fun β => (P.elt β, P.elt (α * β % P.q))
  alice2 : ∀ α ∈ D.support, ∀ β ∈ D.support,
    out1 impl KeyExchange.Alg.alice2 (KeyExchange.paramsWord p) [st α, P.elt β] =
      PMF.pure (P.elt (α * β % P.q))

theorem bind_congr_support {α β : Type} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- One execution of a protocol with the Diffie–Hellman laws. -/
theorem execute_eq {P : ZpParams} {p : KeyExchange.Params} {impl : Impl KeyExchange.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} (h : Laws P p impl D st) :
    KeyExchange.execute p impl = D.bind fun α => D.map fun β =>
      { m1 := P.elt α, m2 := P.elt β, kA := P.elt (α * β % P.q), kB := P.elt (α * β % P.q) } := by
  rw [KeyExchange.execute, h.alice1, PMF.bind_map]
  refine bind_congr_support D fun α hα => ?_
  simp only [Function.comp_apply]
  rw [h.bob α hα, PMF.bind_map, ← PMF.bind_pure_comp]
  refine bind_congr_support D fun β hβ => ?_
  simp only [Function.comp_apply]
  rw [h.alice2 α hα β hβ, PMF.pure_map, mul_comm α β]

/-- **Correctness**: both parties hold `g^{αβ}`, with probability `1`. -/
theorem correct_of_laws {P : ZpParams} {p : KeyExchange.Params} {impl : Impl KeyExchange.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} (h : Laws P p impl D st) : KeyExchange.Correct p impl := by
  unfold KeyExchange.Correct
  have h1 : prob (KeyExchange.execute p impl) (fun e => e.kA = e.kB) = 1 := by
    rw [prob, execute_eq h]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr]
    · simp
    · intro e he
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at he
      obtain ⟨α, _, β, _, rfl⟩ := he
      simp
  rw [h1]
  have : (0 : ℝ) ≤ ((2 : ℝ) ^ p.corrBits)⁻¹ := by positivity
  linarith

/-- **The fair-coin sampler gives a dominated law**: with `α, β ← D` and `D ≤ c₀ · U(Z_q)`
pointwise, the law of `(m₁, m₂, k_A)` is at most `c₀²` times the CDH triple law. -/
theorem dominated_of_laws {P : ZpParams} {p : KeyExchange.Params} {impl : Impl KeyExchange.sig}
    {D : PMF ℕ} {st : ℕ → List Bool} (h : Laws P p impl D st) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hD : ∀ a, D a ≤ ENNReal.ofReal c₀ * uniformZ P.q a) :
    Dominated ((KeyExchange.execute p impl).map obs) (cdhTriples P) (c₀ ^ 2) 0 := by
  refine dominated_of_le fun z => ?_
  rw [execute_eq h, PMF.map_bind, cdhTriples, PMF.bind_apply, PMF.bind_apply]
  rw [show ENNReal.ofReal (c₀ ^ 2) = ENNReal.ofReal c₀ * ENNReal.ofReal c₀ by
    rw [← ENNReal.ofReal_mul hc₀, sq]]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [PMF.map_comp]
  simp only [PMF.map_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun β => ?_
  split_ifs with h1 h2 h2
  · calc D α * D β ≤ (ENNReal.ofReal c₀ * uniformZ P.q α) * (ENNReal.ofReal c₀ * uniformZ P.q β) :=
          mul_le_mul' (hD α) (hD β)
      _ = _ := by ring
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-! ### Submissions -/

/-- A submission for `AnonKeyExchange p` with the implementation `impl`, the cost bound `N`, no
premise for correctness and the premise `(cdh, P, k)` for security. -/
noncomputable def submission (p : KeyExchange.Params) (P : ZpParams) (impl : Impl KeyExchange.sig)
    (N k : ℕ) : Submission (AnonKeyExchange p) cdhRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [cdhPremise P k]
  N := N

/-- **`Spec` for every implementation with the Diffie–Hellman laws**, exponents from the
fair-coin sampler `expSampler q t`: correct, and secure against an eavesdropper with `λ` bits
when CDH has `k` bits at `P` and `2^λ (1 + q/2^t)² F ≤ 2^k`. -/
theorem spec_of_laws (p : KeyExchange.Params) (P : ZpParams) (impl : Impl KeyExchange.sig)
    (st : ℕ → List Bool) (t N k : ℕ) (hq : 1 ≤ P.q) (hκ : 1 ≤ p.corrBits)
    (hlaws : Laws P p impl (expSampler P.q t) st) (hcost : KeyExchange.cost impl ≤ N)
    (hpar : (2 : ℝ) ^ p.secBits * ((1 + (P.q : ℝ) / 2 ^ t) ^ 2 * reformatFactor P p) ≤ 2 ^ k) :
    Spec (AnonKeyExchange p) cdhRegistry (submission p P impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then 1 ≤ p.corrBits ∧ KeyExchange.Correct p impl
    else KeyExchange.EavesdropSecure p impl)
  split_ifs with h0
  · exact ⟨hκ, correct_of_laws hlaws⟩
  · have hd : cdhPremise P k ∈ (submission p P impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.cdh.HardAt P k := hi _ hd
    have hc : (0 : ℝ) ≤ 1 + (P.q : ℝ) / 2 ^ t := by positivity
    refine eavesdropSecure_of_dominated P p impl (sq_nonneg _) le_rfl
      (dominated_of_laws hlaws hc (expSampler_le hq t)) hk ?_
    simpa using hpar

end DH

end Foundations
