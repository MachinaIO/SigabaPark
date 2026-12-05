import Definitions.Def_Foundations_CRHF
import Definitions.Def_Foundations_DLog
import Definitions.Def_Foundations_Impl_Schnorr
import SigabaNeoStd.Machines.Compose.LinCost

/-!
# The discrete-log hash `H_dl(α, β) = g^α u^β`: collision resistance from DL, for every implementation

Boneh–Shoup (v0.6), Section 10.6.1 (pp. 414–415): for a cyclic group `G = ⟨g⟩` of prime order
`q` and a system parameter `u ∈ G` (the book's `h`), `H_dl(α, β) := g^α u^β` on `Z_q × Z_q`.
**Theorem 10.4** (p. 415): `H_dl` is collision resistant under the DL assumption; for every
collision finder `A` there is an "elementary wrapper" `B` with `CRadv[A, H_dl] = DLadv[B, G]`.
`B` receives `u` from its DL challenger, runs `A` on the hash function defined by `u`, and from a
collision `(α, β) ≠ (α', β')` computes `Dlog_g u = (α − α') / (β' − β)` (Fact 10.3, p. 415).

This file states `H_dl` as an implementation of `Foundations.CRHash` (Def_Foundations_CRHF) over
the order-`q` subgroup `⟨g⟩` of `Z_p^*` of a `DLog.ZpParams` `P = (p, q, g)`, and proves the
reduction **for every implementation with the `H_dl` laws** (`Laws`), with the wrapper given as
explicit machines up to the extraction step (`PostSpec`; the explicit extraction machine is in
`Def_Foundations_DLHash_Post`).

## Encodings

* `S = sw P = ⌊log₂ q⌋ + 1`: an exponent `a ∈ Z_q` is the `S`-bit word `GroupDesc.encScalar a`
  (the encoding of DL solutions); a message is a `2S`-bit word `m`, read as the pair
  `(lo m, hi m)` of the numbers of its two halves (least significant bit first, `Schnorr.cval`).
  The message space of `CRHash` is `M = {0,1}^{2S}` (`msgLens = {2S}`).
* The system parameter `Λ` is `P.elt γ`, the `w`-bit word of `u = g^γ mod p`
  (`w = P.width = ⌊log₂ p⌋ + 1`), exactly the DL instance word. The group `(p, q, g)` is fixed
  and hard-wired in the machines (as in the DL assumption, whose parameters are fixed).
* **Digests.** `M` contains words whose halves are not reduced (`lo m ≥ q` or `hi m ≥ q`);
  reducing them mod `q` would make `(α, β)` and `(α + q, β)` an immediate collision. So the
  digest of a *canonical* message (`lo m, hi m < q`) is `1 ‖ enc(g^α u^β mod p)`, and that of a
  non-canonical message is `0 ‖ m` (injective), each zero-padded to `T = {0,1}^{1 + max(w, 2S)}`
  (`digest`). Collisions are then exactly the book's collisions on `Z_q × Z_q`. As the book
  remarks (p. 415), in `Z_p^*` the encoded digest is longer than the message: `H_dl` does not
  compress here; the statement is the book's anyway.

## The laws and the reduction

`Laws P λ impl D`: `P` outputs `Λ = P.elt γ` with `γ ← D`, and `H(P.elt γ, m) = digest γ m`
for `γ` in the support of `D` and every `m ∈ M`. With `D = expSampler q t` (`t` coins reduced
mod `q`) the law of `γ` is at most `c = 1 + q/2^t` times uniform (`NumberKit.expSampler_le`).

`collision_dlog`: a collision `m₀ ≠ m₁`, `digest γ m₀ = digest γ m₁`, has canonical halves with
`hi m₀ ≠ hi m₁`, and `x = Schnorr.exw P (lo m₀) (lo m₁) (hi m₁) (hi m₀) = (α − α')/(β' − β)`
satisfies `g^x = g^γ` (Fact 10.3).

The DL attacker is `B = Pre ⨟ (A ⨟ Post)` (`Machine.andThenLin`): `Pre` (`pre P λ`, explicit)
maps the DL instance `P.elt γ` to `A`'s input `encodeTuple [paramsWord, P.elt γ]`; `Post` is any
machine meeting `PostSpec`: on `encodeTuple [m₀, m₁]` with canonical halves and `hi m₀ ≠ hi m₁`
it outputs `encScalar x`. Its cost is at most `F · cost A` with
`F = factor P λ Post = 500000 · cost(Pre) · 500000 · cost(Post)`
(`Machine.cost_andThenLin_andThenLin_le_mul`).

`cr_of_laws`: if DL has `k` bits at `P` and `2^λ · c · F ≤ 2^k`, then `H` is collision resistant
with `λ` bits (`CRadv ≤ c · DLadv[B]`: equality as in (10.2) for uniform `γ`, up to the sampler's
bias `c`). `spec_of_laws` assembles a `Submission` for `CRHash (params P λ)` over the registry
`dlRegistry` (DL in `Z_p^*` only), with no premise for well-definedness and the premise
`(dl, P, k)` for collision resistance.
-/

namespace Foundations

open SigabaNeo
open scoped ENNReal

namespace DLHash

open DLog NumberKit SigabaNeo.Tape Cslib Turing

/-- The registry with the single assumption DL in `Z_p^*` (`DLog.dl`). -/
noncomputable def dlRegistry : Registry := Registry.of (Name := Unit) fun _ => DLog.dl

/-- The premise "DL has `k` bits at `P`". -/
def dlPremise (P : ZpParams) (k : ℕ) : Premise dlRegistry := ⟨(), P, k⟩

section Encodings

variable (P : ZpParams)

/-- `S = ⌊log₂ q⌋ + 1`, the bits of an exponent. -/
def sw : ℕ := Nat.log2 P.q + 1

/-- The payload length of a digest: `max(w, 2S)`. -/
def padLen : ℕ := max P.width (2 * sw P)

/-- The `CRHash` parameters of `H_dl`: `λ` bits, messages `{0,1}^{2S}`, digests
`{0,1}^{1 + max(w, 2S)}`. -/
def params (secBits : ℕ) : CRHash.Params :=
  { secBits := secBits, msgLens := {2 * sw P}, digestLen := padLen P + 1 }

/-- The first half `α` of a message, as a number. -/
def lo (m : List Bool) : ℕ := Schnorr.cval (m.take (sw P))

/-- The second half `β` of a message, as a number. -/
def hi (m : List Bool) : ℕ := Schnorr.cval (m.drop (sw P))

/-- `g^a u^b mod p` for `u = g^γ mod p`. -/
def hval (γ a b : ℕ) : ℕ := P.g ^ a * (P.g ^ γ % P.p) ^ b % P.p

/-- **The digest** `H_dl(u, m)` for `u = g^γ`: `1 ‖ enc(g^α u^β)` on canonical messages,
`0 ‖ m` otherwise, zero-padded to `1 + max(w, 2S)` bits. -/
def digest (γ : ℕ) (m : List Bool) : List Bool :=
  if lo P m < P.q ∧ hi P m < P.q then
    true :: (bitsLE P.width (hval P γ (lo P m) (hi P m)) ++
      List.replicate (padLen P - P.width) false)
  else false :: (m ++ List.replicate (padLen P - 2 * sw P) false)

/-- The extracted discrete log `(α − α')/(β' − β)` of a collision `(m₀, m₁)`. -/
def xval (m₀ m₁ : List Bool) : ℕ := Schnorr.exw P (lo P m₀) (lo P m₁) (hi P m₁) (hi P m₀)

theorem length_digest (γ : ℕ) (m : List Bool) (hm : m.length = 2 * sw P) :
    (digest P γ m).length = padLen P + 1 := by
  have h1 : P.width ≤ padLen P := le_max_left _ _
  have h2 : 2 * sw P ≤ padLen P := le_max_right _ _
  unfold digest
  split_ifs
  · simp [bitsLE]; omega
  · simp [hm]; omega

end Encodings

/-! ### Collisions give the discrete log (Fact 10.3) -/

section Collision

variable {P : ZpParams}

theorem length_take_sw {m : List Bool} (hm : m.length = 2 * sw P) : (m.take (sw P)).length = sw P := by
  simp [hm]; omega

theorem length_drop_sw {m : List Bool} (hm : m.length = 2 * sw P) : (m.drop (sw P)).length = sw P := by
  simp [hm]; omega

/-- Two messages with the same halves (as numbers) are equal. -/
theorem eq_of_lo_hi {m₀ m₁ : List Bool} (h₀ : m₀.length = 2 * sw P) (h₁ : m₁.length = 2 * sw P)
    (hlo : lo P m₀ = lo P m₁) (hhi : hi P m₀ = hi P m₁) : m₀ = m₁ := by
  have e1 := Schnorr.cval_inj _ _ (by rw [length_take_sw h₀, length_take_sw h₁]) hlo
  have e2 := Schnorr.cval_inj _ _ (by rw [length_drop_sw h₀, length_drop_sw h₁]) hhi
  rw [← List.take_append_drop (sw P) m₀, ← List.take_append_drop (sw P) m₁, e1, e2]

theorem hval_lt (hv : P.Valid) (γ a b : ℕ) : hval P γ a b < 2 ^ P.width :=
  Schnorr.lt_two_pow_width P (Nat.mod_lt _ hv.1.pos)

theorem cast_hval (γ a b : ℕ) :
    (hval P γ a b : ZMod P.p) = Schnorr.gen P ^ (a + γ * b) := by
  rw [hval, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ZMod.natCast_mod,
    Nat.cast_pow, pow_add, pow_mul]

/-- **Fact 10.3**: a collision of `digest γ` within `M` consists of canonical messages with
distinct second halves, and the extracted value is a discrete log of `g^γ`. -/
theorem collision_dlog (hv : P.Valid) (γ : ℕ) {m₀ m₁ : List Bool}
    (h₀ : m₀.length = 2 * sw P) (h₁ : m₁.length = 2 * sw P) (hne : m₀ ≠ m₁)
    (heq : digest P γ m₀ = digest P γ m₁) :
    lo P m₀ < P.q ∧ hi P m₀ < P.q ∧ lo P m₁ < P.q ∧ hi P m₁ < P.q ∧ hi P m₀ ≠ hi P m₁ ∧
      xval P m₀ m₁ < P.q ∧ P.elt (xval P m₀ m₁) = P.elt γ := by
  have := Schnorr.fact_q hv
  unfold digest at heq
  split_ifs at heq with c0 c1 c1
  · obtain ⟨ha, hb⟩ := c0
    obtain ⟨ha', hb'⟩ := c1
    simp only [List.cons.injEq, true_and] at heq
    have hbits := List.append_inj_left' heq (by simp)
    have hh := Schnorr.bitsLE_inj (hval_lt hv _ _ _) (hval_lt hv _ _ _) hbits
    have hz := congrArg (fun n : ℕ => (n : ZMod P.p)) hh
    simp only [cast_hval] at hz
    rw [Schnorr.gen_pow_eq_iff hv] at hz
    push_cast at hz
    -- `β ≠ β'`
    have hbne : hi P m₀ ≠ hi P m₁ := by
      intro hbb
      rw [hbb] at hz
      have hz' : (lo P m₀ : ZMod P.q) = lo P m₁ := by linear_combination hz
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hz'
      exact hne (eq_of_lo_hi h₀ h₁ hz' hbb)
    have hcne : (hi P m₁ : ZMod P.q) - hi P m₀ ≠ 0 := by
      intro h0
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at h0
      exact hbne h0.symm
    have hγ : (γ : ZMod P.q) = ((lo P m₀ : ZMod P.q) - lo P m₁) * ((hi P m₁ : ZMod P.q) - hi P m₀)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hcne]
      linear_combination -hz
    have hxlt : xval P m₀ m₁ < P.q := by
      unfold xval Schnorr.exw
      exact ZMod.val_lt _
    refine ⟨ha, hb, ha', hb', hbne, hxlt, ?_⟩
    rw [Schnorr.elt_eq, Schnorr.elt_eq]
    congr 2
    rw [Schnorr.gen_pow_eq_iff hv, xval, Schnorr.exw, ZMod.natCast_zmod_val, hγ]
  · simp at heq
  · simp at heq
  · simp only [List.cons.injEq, true_and] at heq
    exact absurd (List.append_inj_left' heq rfl) hne

end Collision

/-! ### The laws of an implementation -/

/-- **The output laws of an implementation of `H_dl`** with the exponent sampler `D`: `P` outputs
`Λ = P.elt γ` (the word of `u = g^γ`), `γ ← D`; `H(P.elt γ, m) = digest γ m` for every `γ` in the
support of `D` and every `2S`-bit `m`. -/
structure Laws (P : ZpParams) (secBits : ℕ) (impl : Impl CRHash.sig) (D : PMF ℕ) : Prop where
  setup : CRHash.setup (params P secBits) impl = D.map P.elt
  hash : ∀ γ ∈ D.support, ∀ m : List Bool, m.length = 2 * sw P →
    CRHash.hash (params P secBits) impl (P.elt γ) m = PMF.pure (digest P γ m)

theorem isMsg_iff (P : ZpParams) (secBits : ℕ) (m : List Bool) :
    CRHash.IsMsg (params P secBits) m ↔ m.length = 2 * sw P := by
  simp [CRHash.IsMsg, HasLen, params]

/-- **Well-definedness**: digests have `1 + max(w, 2S)` bits. -/
theorem wellDefined_of_laws {P : ZpParams} {secBits : ℕ} {impl : Impl CRHash.sig} {D : PMF ℕ}
    (h : Laws P secBits impl D) : CRHash.WellDefined (params P secBits) impl := by
  intro Λ m hΛ hm
  rw [h.setup, PMF.support_map] at hΛ
  obtain ⟨γ, hγ, rfl⟩ := hΛ
  rw [isMsg_iff] at hm
  rw [h.hash γ hγ m hm, prob, PMF.toOuterMeasure_pure_apply, if_pos]
  · rfl
  · show (digest P γ m).length = (params P secBits).digestLen
    rw [length_digest P γ m hm]; rfl

/-! ### The wrapper `B = Pre ⨟ (A ⨟ Post)` -/

section Wrapper

variable (P : ZpParams) (secBits : ℕ)

/-- The constant prefix of `A`'s input: the frame of the `CRHash` parameters. -/
def prefixWord : List Bool := MultiTapeTM.frame (CRHash.paramsWord (params P secBits))

/-- The reformatting program (input on tape `0`, output on tape `1`): write `frame pw`, then frame
the `w` input bits. -/
def preProg : Prog 2 :=
  .seq (emitW 1 (prefixWord P secBits)) <| .seq (frameMoveN 1 0 P.width) (emitW 1 [false])

/-- The number of primitives of `preProg`. -/
def prePrims : ℕ := ((prefixWord P secBits).length + 1) + ((3 * P.width + 1) + 2)

theorem pb_preProg : PB (preProg P secBits) (prePrims P secBits) :=
  (pb_emitW 1 _).seq ((pb_frameMoveN 1 0 _).seq (pb_emitW 1 [false]))

theorem wf_preProg : (preProg P secBits).WF :=
  ⟨wf_emitW _ _, wf_frameMoveN _ _ _, wf_emitW _ _⟩

theorem coinFree_preProg : (preProg P secBits).CoinFree := by
  simp only [preProg, Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true]
  exact ⟨coinFree_emitW _ _, coinFree_frameMoveN _ _ _, coinFree_emitW _ _⟩

theorem run_preProg (u : List Bool) (hu : u.length = P.width) :
    Prog.run (preProg P secBits) (inputStore 0 u) 1 =
      encodeTuple [CRHash.paramsWord (params P secBits), u] := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  set s0 := inputStore (0 : Fin 2) u with hs0
  have a0 : s0 0 = u := by simp [hs0, inputStore]
  have a1 : s0 1 = [] := by simp [hs0, inputStore, h01]
  simp only [preProg, Prog.run_seq]
  rw [run_emitW 1 (prefixWord P secBits) s0]
  set s1 := Function.update s0 1 (s0 1 ++ prefixWord P secBits) with hs1
  have b0 : s1 0 = u := by rw [hs1, Function.update_of_ne h01.symm, a0]
  rw [run_frameMoveN h01 P.width s1 (by rw [b0, hu]), run_emitW]
  simp only [Function.update_self, Function.update_of_ne h01, hs1, a1, List.nil_append]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, frame_eq, prefixWord, List.append_assoc]
  rw [a0, List.take_of_length_le (le_of_eq hu)]

/-- **The reformatting machine** `Pre`: on inputs of `w` bits. -/
noncomputable def pre : Machine := progMachine (preProg P secBits) P.width (prePrims P secBits)

theorem pre_run (γ : ℕ) :
    (pre P secBits).run (P.elt γ) =
      PMF.pure (encodeTuple [CRHash.paramsWord (params P secBits), P.elt γ]) := by
  have hl : (P.elt γ).length = P.width := by simp [ZpParams.elt, bitsLE]
  rw [pre, run_progMachine _ (wf_preProg P secBits) (coinFree_preProg P secBits)
    (pb_preProg P secBits) _ (le_of_eq hl), run_preProg P secBits _ hl]

/-- **The extraction step**: on a collision-shaped pair `encodeTuple [m₀, m₁]` (canonical halves,
`hi m₀ ≠ hi m₁`), output the scalar word of `(α − α')/(β' − β)`. Other inputs are unconstrained. -/
def PostSpec (Post : Machine) : Prop :=
  ∀ m₀ m₁ : List Bool, m₀.length = 2 * sw P → m₁.length = 2 * sw P →
    lo P m₀ < P.q → hi P m₀ < P.q → lo P m₁ < P.q → hi P m₁ < P.q → hi P m₀ ≠ hi P m₁ →
    Post.run (encodeTuple [m₀, m₁]) = PMF.pure (P.desc.encScalar (xval P m₀ m₁))

/-- **The DL attacker** `B = Pre ⨟ (A ⨟ Post)`. -/
noncomputable def attacker (Post A : Machine) : Machine :=
  (pre P secBits).andThenLin (A.andThenLin Post)

/-- The cost factor of the wrapper: `cost B ≤ F · cost A`. -/
noncomputable def factor (Post : Machine) : ℕ :=
  (pre P secBits).andThenLinFactor * (500000 * Post.cost)

theorem attacker_cost (Post A : Machine) :
    (attacker P secBits Post A).cost ≤ factor P secBits Post * A.cost := by
  have h := Machine.cost_andThenLin_andThenLin_le_mul (pre P secBits) A Post
  calc (attacker P secBits Post A).cost ≤ _ := h
    _ = factor P secBits Post * A.cost := by rw [factor]; ring

theorem attacker_run (Post A : Machine) (γ : ℕ) :
    (attacker P secBits Post A).run (P.elt γ) =
      (A.run (encodeTuple [CRHash.paramsWord (params P secBits), P.elt γ])).bind Post.run := by
  rw [attacker, Machine.run_andThenLin_andThenLin, pre_run, PMF.pure_bind]

end Wrapper

/-! ### The reduction (Theorem 10.4) -/

section Reduction

variable {P : ZpParams} {secBits : ℕ}

/-- The DL solutions of the instance `g^γ`. -/
def sols (P : ZpParams) (γ : ℕ) : Set (List Bool) :=
  {w | ∃ β : P.desc.Exp, P.desc.elt β.val = P.desc.elt γ ∧ w = P.desc.encScalar β.val}

theorem toOM_le_one {α : Type} (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self s μ a).trans_eq μ.tsum_coe

/-- The winning indicator of the collision game on `A`'s output `out` (as in `CRHash.crExp`). -/
noncomputable def winK (p : CRHash.Params) (impl : Impl CRHash.sig) (Λ out : List Bool) : PMF Bool :=
  match decodeArgs 2 out with
  | some [m₀, m₁] => CRHash.isCollision p impl Λ m₀ m₁
  | _ => PMF.pure false

theorem toOuterMeasure_le_of_true {μ : PMF Bool} {ν : PMF (List Bool)} {S : Set (List Bool)}
    (h : true ∈ μ.support → ν.toOuterMeasure S = 1) :
    μ.toOuterMeasure {w | w = true} ≤ ν.toOuterMeasure S := by
  by_cases ht : true ∈ μ.support
  · rw [h ht]; exact toOM_le_one _ _
  · have : μ.toOuterMeasure {w | w = true} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro w hw hw'
      rw [Set.mem_setOf_eq] at hw'
      subst hw'
      exact ht hw
    rw [this]; exact bot_le

/-- **Pointwise**: wherever `A`'s output is a collision for `Λ = g^γ`, `Post` outputs a
discrete log of `g^γ`. -/
theorem win_le (hv : P.Valid) {impl : Impl CRHash.sig} {D : PMF ℕ} (h : Laws P secBits impl D)
    {Post : Machine} (hP : PostSpec P Post) {γ : ℕ} (hγ : γ ∈ D.support) (out : List Bool) :
    (winK (params P secBits) impl (P.elt γ) out).toOuterMeasure {w | w = true} ≤
      (Post.run out).toOuterMeasure (sols P γ) := by
  refine toOuterMeasure_le_of_true fun ht => ?_
  unfold winK at ht
  split at ht
  · rename_i m₀ m₁ hdec
    unfold CRHash.isCollision at ht
    split_ifs at ht with hc
    · obtain ⟨hm₀, hm₁, hne⟩ := hc
      rw [isMsg_iff] at hm₀ hm₁
      rw [h.hash γ hγ m₀ hm₀, h.hash γ hγ m₁ hm₁, PMF.pure_bind, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff, eq_comm, decide_eq_true_iff] at ht
      obtain ⟨ha, hb, ha', hb', hbne, hxlt, hel⟩ := collision_dlog hv γ hm₀ hm₁ hne ht
      rw [← decodeArgs_eq_some' hdec, hP m₀ m₁ hm₀ hm₁ ha hb ha' hb' hbne,
        PMF.toOuterMeasure_pure_apply, if_pos]
      exact ⟨⟨xval P m₀ m₁, show xval P m₀ m₁ < P.q - 1 + 1 by omega⟩, hel, rfl⟩
    · simp at ht
  · simp at ht
where
  decodeArgs_eq_some' {n : ℕ} {w : List Bool} {xs : List (List Bool)}
      (h : decodeArgs n w = some xs) : encodeTuple xs = w := by
    unfold decodeArgs at h
    split_ifs at h with hh
    cases h
    exact (Classical.choose_spec hh).2

theorem lt_of_dom {q : ℕ} (hq : 1 ≤ q) {D : PMF ℕ} {c : ℝ}
    (hD : ∀ a, D a ≤ ENNReal.ofReal c * uniformZ q a) {a : ℕ} (ha : a ∈ D.support) : a < q := by
  by_contra hlt
  have h0 : uniformZ q a = 0 := by
    rw [uniformZ, PMF.map_apply]
    refine ENNReal.tsum_eq_zero.mpr fun i => ?_
    have := i.isLt
    rw [if_neg (by omega)]
  have := hD a
  rw [h0, mul_zero, nonpos_iff_eq_zero] at this
  exact (PMF.mem_support_iff _ _).mp ha this

/-- **Theorem 10.4**: collision resistance with `λ` bits from DL with `k` bits, for every
implementation with the `H_dl` laws whose sampler is at most `c` times uniform, whenever
`2^λ · c · F ≤ 2^k` with `F = factor P λ Post`. -/
theorem cr_of_laws (hv : P.Valid) {impl : Impl CRHash.sig} {D : PMF ℕ}
    (h : Laws P secBits impl D) {c : ℝ} (hc : 0 ≤ c) (hD : ∀ a, D a ≤ ENNReal.ofReal c * uniformZ P.q a)
    {Post : Machine} (hP : PostSpec P Post) {k : ℕ} (hk : DLog.dl.HardAt P k)
    (hpar : (2 : ℝ) ^ secBits * (c * factor P secBits Post) ≤ 2 ^ k) :
    CRHash.CollisionResistant (params P secBits) impl := by
  intro A
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  set x : ℕ → List Bool := fun γ => encodeTuple [CRHash.paramsWord (params P secBits), P.elt γ]
  set F : ℕ → ℝ≥0∞ := fun γ => ∑' out, A.run (x γ) out *
    (winK (params P secBits) impl (P.elt γ) out).toOuterMeasure {w | w = true} with hF
  set G : ℕ → ℝ≥0∞ := fun γ => ∑' out, A.run (x γ) out * (Post.run out).toOuterMeasure (sols P γ)
    with hG
  have hadvE : prob (CRHash.crExp (params P secBits) impl A) (fun w => w = true) =
      (∑' γ, D γ * F γ).toReal := by
    rw [CRHash.crExp, prob_bind_eq, h.setup, tsum_map_mul]
    congr 1
    refine tsum_congr fun γ => ?_
    rw [PMF.toOuterMeasure_bind_apply]
    rfl
  have hgainE : (DLog.dl.problem P).gain (attacker P secBits Post A) = (∑' γ, uniformZ P.q γ * G γ).toReal := by
    change (attacker P secBits Post A).solveProb (P.desc.dlLaw) = _
    rw [solveProb_eq, GroupDesc.dlLaw, tsum_map_mul]
    congr 1
    refine tsum_congr fun γ => ?_
    congr 1
    rw [show P.desc.elt γ = P.elt γ from rfl, attacker_run, PMF.toOuterMeasure_bind_apply]
    rfl
  have hG1 : ∀ γ, G γ ≤ 1 := fun γ =>
    (ENNReal.tsum_le_tsum fun out => mul_le_of_le_one_right' (toOM_le_one _ _)).trans_eq
      (PMF.tsum_coe _)
  have hsumG : ∑' γ, uniformZ P.q γ * G γ ≤ 1 :=
    (ENNReal.tsum_le_tsum fun γ => mul_le_of_le_one_right' (hG1 γ)).trans_eq (PMF.tsum_coe _)
  have hfin : ∑' γ, uniformZ P.q γ * G γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsumG
  have hle : ∑' γ, D γ * F γ ≤ ENNReal.ofReal c * ∑' γ, uniformZ P.q γ * G γ := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun γ => ?_
    by_cases hγ : γ ∈ D.support
    · have hFG : F γ ≤ G γ :=
        ENNReal.tsum_le_tsum fun out => mul_le_mul' le_rfl (win_le hv h hP hγ out)
      calc D γ * F γ ≤ (ENNReal.ofReal c * uniformZ P.q γ) * G γ := mul_le_mul' (hD γ) hFG
        _ = _ := by ring
    · rw [PMF.mem_support_iff, not_not] at hγ
      rw [hγ, zero_mul]; exact bot_le
  have hadv : prob (CRHash.crExp (params P secBits) impl A) (fun w => w = true) ≤
      c * (DLog.dl.problem P).gain (attacker P secBits Post A) + 0 := by
    rw [hadvE, hgainE, add_zero]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle).trans
      (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact winBits_of_reduction hc le_rfl (Machine.one_le_cost A) hadv (attacker_cost P secBits Post A)
    (hk _) (by show (2 : ℝ) ^ secBits * (c * _ + 2 ^ k * 0) ≤ 2 ^ k; simpa using hpar)

end Reduction

/-! ### Submissions -/

/-- A submission for `CRHash (params P λ)` with the implementation `impl`, the cost bound `N`, no
premise for well-definedness and the premise `(dl, P, k)` for collision resistance. -/
noncomputable def submission (P : ZpParams) (secBits : ℕ) (impl : Impl CRHash.sig) (N k : ℕ) :
    Submission (CRHash (params P secBits)) dlRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [dlPremise P k]
  N := N

/-- **`Spec` for every implementation with the `H_dl` laws**, exponent `γ` from the fair-coin
sampler `expSampler q t`, and every extraction machine `Post` meeting `PostSpec`: well defined,
and collision resistant with `λ` bits when DL has `k` bits at `P` and
`2^λ (1 + q/2^t) F ≤ 2^k`, `F = factor P λ Post`. -/
theorem spec_of_laws (P : ZpParams) (secBits : ℕ) (impl : Impl CRHash.sig) (t N k : ℕ)
    (hv : P.Valid) (hlaws : Laws P secBits impl (expSampler P.q t)) (Post : Machine)
    (hP : PostSpec P Post) (hcost : CRHash.cost impl ≤ N)
    (hpar : (2 : ℝ) ^ secBits * ((1 + (P.q : ℝ) / 2 ^ t) * factor P secBits Post) ≤ 2 ^ k) :
    Spec (CRHash (params P secBits)) dlRegistry (submission P secBits impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then CRHash.WellDefined (params P secBits) impl
    else CRHash.CollisionResistant (params P secBits) impl)
  split_ifs with h0
  · exact wellDefined_of_laws hlaws
  · have hd : dlPremise P k ∈ (submission P secBits impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    have hq : 1 ≤ P.q := hv.2.1.one_lt.le
    exact cr_of_laws hv hlaws (by positivity) (expSampler_le hq t) hP hk hpar

end DLHash

end Foundations
