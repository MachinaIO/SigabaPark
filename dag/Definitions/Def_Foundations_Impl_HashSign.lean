import Definitions.Def_Foundations_Signature
import Definitions.Def_Foundations_CRHF
import Definitions.Def_Foundations_Impl_CarterWegmanPoly
import Definitions.Def_Foundations_InlineRelay
import Definitions.Def_Foundations_Impl_EtM

/-!
# Hash-and-sign: Theorem 13.1

Boneh–Shoup (v0.6), Section 13.2 (pp. 532–533): for a signature scheme `S = (G, S, V)` over
`(M, Σ)` and a hash function `H : M' → M`, the scheme `S' = (G, S', V')` over `(M', Σ)` is

  `S'(sk, m) := S(sk, H(m))`, `V'(pk, m, σ) := V(pk, H(m), σ)`   (13.1)

Theorem 13.1 (p. 533): if `S` is secure and `H` is collision resistant, `S'` is secure; for every
adversary `A` of `S'` there are an adversary `B_S` of `S` and a collision finder `B_H` of `H`,
elementary wrappers around `A`, with

  `SIGadv[A, S'] ≤ SIGadv[B_S, S] + CRadv[B_H, H]`.

This file proves the theorem for the primitives `Foundations.Signature`
(`Def_Foundations_Signature`) and `Foundations.CRHash` (`Def_Foundations_CRHF`), for **any**
implementation of `S'` whose algorithms have the laws of (13.1) built from implementations `s` of
`S` and `hI` of `H` (`IsHashSignImpl`), and **any** reduction machines with the laws of `B_S` and
`B_H` (`SReductionLaw`, `HReductionLaw`), with explicit cost factors.

**The hash key.** `Foundations.CRHash` is the system-parameter formulation of Section 8.1.1: `H`
is `H(Λ, ·)` for `Λ ←R P`. The key generation `G'` of `S'` draws `Λ ←R P` and `(pk, sk) ←R G`
and outputs `pk' = (Λ, pk)` and `sk' = (Λ, sk)` (the words `encodeTuple [Λ, pk]`,
`encodeTuple [Λ, sk]`): the hash key is part of the public key, which the adversary receives, and
`S'` and `V'` hash with it.

**Parameters.** `params λ pH`: `S'` at `λ` bits on the message space of `H` (`pH.msgLens`). The
digests of `H` must be messages of `S`: `pH.digestLen ∈ pS.msgLens` (`DigestIsMsg`), together with
`CRHash.WellDefined pH hI` (`H(Λ, m) ∈ {0,1}^t`).

**Signature length.** `V'` rejects signatures longer than `sigCap s`, the clock of the machine
of `S` (a machine writes at most one output bit per step, so no honest signature is longer,
`sigLe`): a machine with a clock cannot pass an arbitrarily long `σ` on to `V`. This only makes
`V'` reject more, so it costs nothing in the proofs (as the tag-length cap of encrypt-then-MAC).

**Determinism.** `H` and `V` are deterministic algorithms (`randomized := false`), so their laws
are point masses (`CarterWegmanPoly.run_pure`); `hashFn Λ m` and `verFn pk m σ` are their values.

**Main results.**

* `correct_of_isHashSignImpl`: if `S` is correct and `H` is well defined with digests in the
  message space of `S`, `S'` is correct.
* `forgeExp_eq` (Game 0): the attack game against `S'` is the joint experiment `joint` (`Λ`, the
  keys of `S`, the run of `A` against the emulated signer `hsEmu`) followed by the verification.
* `sRun_eq`: the challenger emulated by `B_S` (`sEmu`: hash the query, relay it to the signing
  challenger of `S`) is the signer of `S'`, the state mapped by `hashLog` (the signed pairs
  `(H(mᵢ), σᵢ)`).
* `wins_split`: a winning forgery `(m, σ)` of `A` either has `H(m) ∉ {H(m₁), …}`, so that
  `(H(m), σ)` is a winning forgery against `S` (`EvS`), or `H(m) = H(mᵢ)` for a queried
  `mᵢ ≠ m`, a collision (`EvH`).
* `advantage_le`: **`SIGadv[A, S'] ≤ SIGadv[B_S, S] + CRadv[B_H, H]`** for every `B_S`, `B_H`
  with the reduction laws.
* `secure_of_reductions`: if `S` is secure with `λ_S` bits, `H` is collision resistant with
  `λ_H` bits, and every `A` has reductions with `cost B_S ≤ R_S · cost A` and
  `cost B_H ≤ R_H · cost A`, then `S'` is secure with `λ` bits as soon as
  `2^(λ+1) · R_S ≤ 2^λ_S` and `2^(λ+1) · R_H ≤ 2^λ_H` (one bit for the sum of two advantages).

**Modelling choices.**

* `IsHashSignImpl` states the laws of `G'` (exactly), and of `S'` and `V'` on the key words
  `encodeTuple [Λ, sk]`, `encodeTuple [Λ, pk]` that `G'` may output and on the messages of `M'`
  (the attack game only reads `V'` on these). The reduction laws are likewise stated on the keys
  of `G` and the system parameters of `P` only (machines with a clock read words of bounded
  length; those are at most the clocks of `G` and `P` long).
* `B_S` keeps oracle channels: it draws `Λ ←R P`, runs `A` on `(params', (Λ, pk))`, answers a
  query `m ∈ M'` with the answer of its own signing challenger to `H(Λ, m)` (other queries with the
  empty word), and turns `A`'s output `(m, σ)` into `(H(Λ, m), σ)` (`SReductionLaw`; the
  post-processing is any kernel `post` with that law on pairs whose first component is a message,
  `PostS`).
* `B_H` is a search machine without oracles: on `(paramsH, Λ)` it draws `(pk, sk) ←R G`, runs
  `A` on `(params', (Λ, pk))` against the signer it simulates (`hsEmu`: `S(sk, H(Λ, m))` on
  `m ∈ M'`), and from `A`'s output `(m, σ)` and the list of queries `m₁, m₂, …` outputs a pair
  (`HReductionLaw`; the post-processing is any kernel `post` that outputs a collision `(mᵢ, m)`
  whenever a queried message `mᵢ ≠ m` has `H(Λ, mᵢ) = H(Λ, m)`, `PostH`).
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace HashSign

/-! ### Generic facts about `prob` -/

theorem outer_le_one {α : Type} (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≤ 1 :=
  (μ.toOuterMeasure_mono (Set.subset_univ _)).trans
    (le_of_eq ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))

theorem outer_ne_top {α : Type} (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one μ s)

/-- An event of a composed experiment, which happens only above the event `W` of the first
stage, has at most the probability of `W`. -/
theorem prob_bind_le {α β : Type} (μ : PMF α) (k : α → PMF β) (E : β → Prop) (W : α → Prop)
    (h : ∀ x ∈ μ.support, ∀ y ∈ (k x).support, E y → W x) :
    prob (μ.bind k) E ≤ prob μ W := by
  unfold prob
  refine ENNReal.toReal_mono (outer_ne_top μ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hW : W x
    · rw [Set.indicator_of_mem (show x ∈ {a | W a} from hW)]
      calc μ x * (k x).toOuterMeasure {b | E b} ≤ μ x * 1 := by
            gcongr
            exact outer_le_one _ _
        _ = μ x := mul_one _
    · have h0 : (k x).toOuterMeasure {b | E b} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro y hy hE
        exact hW (h x hx y hy hE)
      rw [h0, mul_zero]
      exact zero_le
  · rw [(PMF.apply_eq_zero_iff μ x).mpr hx, zero_mul]
    exact zero_le

/-- An event `W` of the first stage, above which the composed experiment surely ends in `E`, has
at most the probability of `E`. -/
theorem prob_le_bind {α β : Type} (μ : PMF α) (k : α → PMF β) (E : β → Prop) (W : α → Prop)
    (h : ∀ x ∈ μ.support, W x → ∀ y ∈ (k x).support, E y) :
    prob μ W ≤ prob (μ.bind k) E := by
  unfold prob
  refine ENNReal.toReal_mono (outer_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hW : W x
    · rw [Set.indicator_of_mem (show x ∈ {a | W a} from hW)]
      have h1 : (k x).toOuterMeasure {b | E b} = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun y hy => h x hx hW y hy
      rw [h1, mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ {a | W a} from hW)]
      exact zero_le
  · calc Set.indicator {a | W a} (⇑μ) x ≤ μ x := Set.indicator_le_self _ _ x
      _ = 0 := (PMF.apply_eq_zero_iff μ x).mpr hx
      _ ≤ _ := zero_le

/-- The union bound, on the support. -/
theorem prob_le_add {α : Type} (μ : PMF α) (W E₁ E₂ : α → Prop)
    (h : ∀ x ∈ μ.support, W x → E₁ x ∨ E₂ x) :
    prob μ W ≤ prob μ E₁ + prob μ E₂ := by
  unfold prob
  rw [← ENNReal.toReal_add (outer_ne_top _ _) (outer_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨outer_ne_top _ _, outer_ne_top _ _⟩) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hW : W x
    · rw [Set.indicator_of_mem (show x ∈ {a | W a} from hW)]
      rcases h x hx hW with h1 | h2
      · rw [Set.indicator_of_mem (show x ∈ {a | E₁ a} from h1)]
        exact le_add_right le_rfl
      · rw [Set.indicator_of_mem (show x ∈ {a | E₂ a} from h2)]
        exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem (show x ∉ {a | W a} from hW)]
      exact zero_le
  · calc Set.indicator {a | W a} (⇑μ) x ≤ μ x := Set.indicator_le_self _ _ x
      _ = 0 := (PMF.apply_eq_zero_iff μ x).mpr hx
      _ ≤ _ := zero_le

/-- An event of probability `1` under a point mass holds at the point. -/
theorem of_prob_pure_eq_one {α : Type} (a : α) (E : α → Prop) (h : prob (PMF.pure a) E = 1) :
    E a := by
  by_contra hE
  unfold prob at h
  rw [PMF.toOuterMeasure_pure_apply, if_neg (show a ∉ {x | E x} from hE)] at h
  simp at h

/-- A word decoded as a tuple is the encoding of that tuple. -/
theorem decodeArgs_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : xs.length = n ∧ encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hw
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hw

/-- The pair `(a, b)` decodes as itself. -/
theorem decodeArgs_pair (a b : List Bool) : decodeArgs 2 (encodeTuple [a, b]) = some [a, b] := by
  have hex : ∃ xs : List (List Bool), xs.length = 2 ∧ encodeTuple xs = encodeTuple [a, b] :=
    ⟨[a, b], rfl, rfl⟩
  unfold decodeArgs
  rw [dif_pos hex]
  exact congrArg some (encodeTuple_injective (Classical.choose_spec hex).2)

/-! ### Deterministic algorithms -/

/-- The parameters of `S'` at `λ` bits: the messages of `H`. -/
def params (secBits : ℕ) (pH : CRHash.Params) : Signature.Params :=
  { secBits := secBits, msgLens := pH.msgLens }

theorem isMsg_params {secBits : ℕ} {pH : CRHash.Params} {m : List Bool} :
    Signature.IsMsg (params secBits pH) m ↔ CRHash.IsMsg pH m := Iff.rfl

/-- The digests of `H` are messages of `S`. -/
def DigestIsMsg (pS : Signature.Params) (pH : CRHash.Params) : Prop :=
  pH.digestLen ∈ pS.msgLens

theorem hash_pure (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ m : List Bool) :
    ∃ y, CRHash.hash pH hI Λ m = PMF.pure y := by
  obtain ⟨y, hy⟩ := CarterWegmanPoly.run_pure (hI.machine CRHash.Alg.hash)
    (hI.deterministic CRHash.Alg.hash rfl) (encodeTuple (CRHash.paramsWord pH :: [Λ, m]))
  refine ⟨(decodeTuple (CRHash.sig CRHash.Alg.hash).outputs.length y).getD 0 [], ?_⟩
  unfold CRHash.hash out1 Impl.run
  rw [hy]
  simp

/-- The value `H(Λ, m)`. -/
noncomputable def hashFn (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ m : List Bool) :
    List Bool :=
  Classical.choose (hash_pure pH hI Λ m)

theorem hash_eq (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ m : List Bool) :
    CRHash.hash pH hI Λ m = PMF.pure (hashFn pH hI Λ m) :=
  Classical.choose_spec (hash_pure pH hI Λ m)

theorem verify_pure (pS : Signature.Params) (s : Impl Signature.sig) (pk m σ : List Bool) :
    ∃ y, Signature.verify pS s pk m σ = PMF.pure y := by
  obtain ⟨y, hy⟩ := CarterWegmanPoly.run_pure (s.machine Signature.Alg.verify)
    (s.deterministic Signature.Alg.verify (by decide))
    (encodeTuple (Signature.paramsWord pS :: [pk, m, σ]))
  refine ⟨(decodeTuple (Signature.sig Signature.Alg.verify).outputs.length y).getD 0 [], ?_⟩
  unfold Signature.verify out1 Impl.run
  rw [hy]
  simp

/-- The output word of `V(pk, m, σ)`. -/
noncomputable def verFn (pS : Signature.Params) (s : Impl Signature.sig) (pk m σ : List Bool) :
    List Bool :=
  Classical.choose (verify_pure pS s pk m σ)

theorem verify_eq (pS : Signature.Params) (s : Impl Signature.sig) (pk m σ : List Bool) :
    Signature.verify pS s pk m σ = PMF.pure (verFn pS s pk m σ) :=
  Classical.choose_spec (verify_pure pS s pk m σ)

/-- A digest of a message under a system parameter of `P` is a message of `S`. -/
theorem hashFn_isMsg {pS : Signature.Params} {pH : CRHash.Params} {hI : Impl CRHash.sig}
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) {Λ m : List Bool}
    (hΛ : Λ ∈ (CRHash.setup pH hI).support) (hm : CRHash.IsMsg pH m) :
    Signature.IsMsg pS (hashFn pH hI Λ m) := by
  have h := hwd Λ m hΛ hm
  rw [hash_eq] at h
  have hl := of_prob_pure_eq_one _ (fun h : List Bool => h.length = pH.digestLen) h
  show (hashFn pH hI Λ m).length ∈ pS.msgLens
  rw [hl]
  exact hd

/-! ### The hash-and-sign scheme -/

section Laws

variable (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- **The law of `G'`**: `Λ ←R P`, `(pk, sk) ←R G`, output `((Λ, pk), (Λ, sk))`. -/
noncomputable def keyGenLaw : PMF (List Bool × List Bool) :=
  (CRHash.setup pH hI).bind fun Λ =>
    (Signature.keyGen pS s).map fun k => (encodeTuple [Λ, k.1], encodeTuple [Λ, k.2])

/-- **The law of `S'((Λ, sk), m)`**: `S(sk, H(Λ, m))`. -/
noncomputable def signLaw (Λ sk m : List Bool) : PMF (List Bool) :=
  (CRHash.hash pH hI Λ m).bind fun h => Signature.sign pS s sk h

/-- The longest signature `V'` accepts: the clock of the machine of `S` (no signature of `S` is
longer, `sigLe`). -/
def sigCap (s : Impl Signature.sig) : ℕ := (s.machine Signature.Alg.sign).time

/-- **The law of `V'((Λ, pk), m, σ)`**: `V(pk, H(Λ, m), σ)` if `|σ| ≤ sigCap s`; otherwise
reject (the empty word). -/
noncomputable def verLaw (Λ pk m σ : List Bool) : PMF (List Bool) :=
  if σ.length ≤ sigCap s then
    (CRHash.hash pH hI Λ m).bind fun h => Signature.verify pS s pk h σ
  else PMF.pure []

end Laws

/-- **No signature of `S` is longer than `sigCap s`.** -/
theorem sigLe (pS : Signature.Params) (s : Impl Signature.sig) (sk m σ : List Bool)
    (hσ : σ ∈ (Signature.sign pS s sk m).support) : σ.length ≤ sigCap s := by
  have hlen : (Signature.sig Signature.Alg.sign).outputs.length = 1 := by decide
  simp only [Signature.sign, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at hσ
  obtain ⟨w, hw, rfl⟩ := hσ
  exact (EtM.length_decode_le w).trans (EtM.length_run_le _ _ _ hw)

/-- **The laws of `S'`** (13.1), built from `s` (for `S`) and `hI` (for `H`): the law of `G'`,
and the laws of `S'` and `V'` on the keys `G'` may output (`Λ` from `P`, `(pk, sk)` from `G`) and
the messages of `M'`. -/
def IsHashSignImpl (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    (s : Impl Signature.sig) (hI : Impl CRHash.sig) (impl : Impl Signature.sig) : Prop :=
  Signature.keyGen (params secBits pH) impl = keyGenLaw pS pH s hI ∧
  (∀ Λ ∈ (CRHash.setup pH hI).support, ∀ k ∈ (Signature.keyGen pS s).support,
    ∀ m : List Bool, CRHash.IsMsg pH m →
      Signature.sign (params secBits pH) impl (encodeTuple [Λ, k.2]) m =
        signLaw pS pH s hI Λ k.2 m) ∧
  (∀ Λ ∈ (CRHash.setup pH hI).support, ∀ k ∈ (Signature.keyGen pS s).support,
    ∀ m σ : List Bool, CRHash.IsMsg pH m →
      Signature.verify (params secBits pH) impl (encodeTuple [Λ, k.1]) m σ =
        verLaw pS pH s hI Λ k.1 m σ)

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig} {impl : Impl Signature.sig}

/-! ### Correctness -/

/-- **Correctness of `S'`**: if `S` is correct, and `H` is well defined with digests that are
messages of `S`, then `V'((Λ, pk), m, S'((Λ, sk), m))` accepts with probability `1`. -/
theorem correct_of_isHashSignImpl (h : IsHashSignImpl secBits pS pH s hI impl)
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) (hS : Signature.Correct pS s) :
    Signature.Correct (params secBits pH) impl := by
  intro keys hkeys m hm
  rw [h.1, keyGenLaw, PMF.mem_support_bind_iff] at hkeys
  obtain ⟨Λ, hΛ, hk⟩ := hkeys
  rw [PMF.mem_support_map_iff] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  have hm' : CRHash.IsMsg pH m := hm
  unfold Signature.verifyLaw
  rw [h.2.1 Λ hΛ k hk m hm', signLaw, hash_eq, PMF.pure_bind]
  have hv : ∀ σ ∈ (Signature.sign pS s k.2 (hashFn pH hI Λ m)).support,
      Signature.verify (params secBits pH) impl (encodeTuple [Λ, k.1]) m σ =
        Signature.verify pS s k.1 (hashFn pH hI Λ m) σ := fun σ hσ => by
    rw [h.2.2 Λ hΛ k hk m σ hm', verLaw, if_pos (sigLe pS s _ _ σ hσ), hash_eq, PMF.pure_bind]
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hv]
  exact hS k hk _ (hashFn_isMsg hwd hd hΛ hm')

/-! ### The emulated signers -/

/-- **The signer simulated by `B_H`** (and the signer of `S'`): a message `m ∈ M'` is answered
with `σ ←R S(sk, H(Λ, m))` and recorded as `(m, σ)`; other queries with the empty word. -/
noncomputable def hsEmu (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (Λ sk : List Bool) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) := fun q log =>
  if CRHash.IsMsg pH q.2 then
    (Signature.sign pS s sk (hashFn pH hI Λ q.2)).map fun σ => (σ, log ++ [(q.2, σ)])
  else PMF.pure ([], log)

/-- **The challenger emulated by `B_S`** with its own signing challenger `O`: a message
`m ∈ M'` is relayed to `O` as the signing query `H(Λ, m)`; other queries get the empty word. The
state is `O`'s. -/
noncomputable def sEmu {τ : Type} (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ : List Bool)
    (O : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 1 × List Bool → StateT τ PMF (List Bool) := fun q st =>
  if CRHash.IsMsg pH q.2 then O (0, hashFn pH hI Λ q.2) st else PMF.pure ([], st)

/-- The signed pairs of `S` behind the signed pairs of `S'`: `(H(Λ, mᵢ), σᵢ)` for the recorded
messages `mᵢ ∈ M'`. -/
noncomputable def hashLog (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ : List Bool)
    (log : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  (log.filter fun x => decide (CRHash.IsMsg pH x.1)).map fun x => (hashFn pH hI Λ x.1, x.2)

/-- The signer of `S'` with the key `(Λ, sk)` is `hsEmu`. -/
theorem signOracle_eq (h : IsHashSignImpl secBits pS pH s hI impl) {Λ : List Bool}
    (hΛ : Λ ∈ (CRHash.setup pH hI).support) {k : List Bool × List Bool}
    (hk : k ∈ (Signature.keyGen pS s).support) :
    Signature.signOracle (params secBits pH) impl none (encodeTuple [Λ, k.2]) =
      hsEmu pS pH s hI Λ k.2 := by
  funext q log
  unfold Signature.signOracle hsEmu
  by_cases hq : CRHash.IsMsg pH q.2
  · have hq' : Signature.IsMsg (params secBits pH) q.2 := hq
    simp only [hq', hq, Option.all_none, and_self, if_true]
    rw [h.2.1 Λ hΛ k hk q.2 hq, signLaw, hash_eq, PMF.pure_bind]
  · have hq' : ¬ Signature.IsMsg (params secBits pH) q.2 := hq
    simp only [hq', hq, false_and, if_false]

/-- **The challenger of `B_S` is the signer of `S'`**, the state mapped by `hashLog`. -/
theorem sEmu_eq (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) {Λ : List Bool}
    (hΛ : Λ ∈ (CRHash.setup pH hI).support) (sk : List Bool) (q : Fin 1 × List Bool)
    (log : List (List Bool × List Bool)) :
    sEmu pH hI Λ (Signature.signOracle pS s none sk) q (hashLog pH hI Λ log) =
      (hsEmu pS pH s hI Λ sk q log).map fun r => (r.1, hashLog pH hI Λ r.2) := by
  unfold sEmu hsEmu
  by_cases hq : CRHash.IsMsg pH q.2
  · rw [if_pos hq, if_pos hq]
    unfold Signature.signOracle
    rw [if_pos ⟨hashFn_isMsg hwd hd hΛ hq, rfl⟩, PMF.map_comp]
    congr 1
    funext σ
    simp [hashLog, List.filter_append, hq]
  · rw [if_neg hq, if_neg hq, PMF.pure_map]

/-- The run of `A` against the challenger of `B_S`. -/
theorem sRun_eq (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) {Λ : List Bool}
    (hΛ : Λ ∈ (CRHash.setup pH hI).support) (sk x : List Bool) (A : Machine 1) :
    A.runWith (sEmu pH hI Λ (Signature.signOracle pS s none sk)) x [] =
      (A.runWith (hsEmu pS pH s hI Λ sk) x []).map fun r => (r.1, hashLog pH hI Λ r.2) :=
  Relay.runWith_stateMap _ _ (hashLog pH hI Λ) (fun q log => sEmu_eq hwd hd hΛ sk q log) _ []

/-! ### The reductions -/

/-- The input word of `A`: the parameters of `S'` and the public key `(Λ, pk)`. -/
def advInput (secBits : ℕ) (pH : CRHash.Params) (Λ pk : List Bool) : List Bool :=
  encodeTuple [Signature.paramsWord (params secBits pH), encodeTuple [Λ, pk]]

/-- The post-processing of `B_S`: a forgery `(m, σ)` with `m ∈ M'` becomes `(H(Λ, m), σ)`. -/
def PostS (pH : CRHash.Params) (hI : Impl CRHash.sig)
    (post : List Bool → List Bool → PMF (List Bool)) : Prop :=
  ∀ Λ m σ : List Bool, CRHash.IsMsg pH m →
    post Λ (encodeTuple [m, σ]) = PMF.pure (encodeTuple [hashFn pH hI Λ m, σ])

/-- **The law of the signature adversary `B_S` of `A`** (proof of Theorem 13.1): against the
signing challenger of `s` with any key `sk`, `B_S` run on `(params, pk)` draws `Λ ←R P`, runs `A`
on `(params', (Λ, pk))` against `sEmu`, and outputs the post-processing of `A`'s output. -/
def SReductionLaw (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A B : Machine 1) : Prop :=
  ∃ post : List Bool → List Bool → PMF (List Bool), PostS pH hI post ∧
    ∀ k ∈ (Signature.keyGen pS s).support,
      B.runWith (Signature.signOracle pS s none k.2) (encodeTuple [Signature.paramsWord pS, k.1])
          [] =
        (CRHash.setup pH hI).bind fun Λ =>
          (A.runWith (sEmu pH hI Λ (Signature.signOracle pS s none k.2))
            (advInput secBits pH Λ k.1) []).bind fun r => (post Λ r.1).map fun w => (w, r.2)

/-- `(a, b)` is a collision of `H(Λ, ·)` in `M'`. -/
def IsColl (pH : CRHash.Params) (hI : Impl CRHash.sig) (Λ a b : List Bool) : Prop :=
  CRHash.IsMsg pH a ∧ CRHash.IsMsg pH b ∧ a ≠ b ∧ hashFn pH hI Λ a = hashFn pH hI Λ b

/-- The post-processing of `B_H`: from the queried messages `ms` and `A`'s output `(m, σ)` with
`m ∈ M'`, whenever a queried message `mᵢ ∈ M'`, `mᵢ ≠ m`, has `H(Λ, mᵢ) = H(Λ, m)`, output (surely)
a collision `(a, b)`. -/
def PostH (pH : CRHash.Params) (hI : Impl CRHash.sig)
    (post : List Bool → List (List Bool) → List Bool → PMF (List Bool)) : Prop :=
  ∀ Λ m σ : List Bool, ∀ ms : List (List Bool), CRHash.IsMsg pH m →
    (∃ mi ∈ ms, IsColl pH hI Λ mi m) →
      ∀ w ∈ (post Λ ms (encodeTuple [m, σ])).support,
        ∃ a b, w = encodeTuple [a, b] ∧ IsColl pH hI Λ a b

/-- **The law of the collision finder `B_H` of `A`** (proof of Theorem 13.1): on
`(paramsH, Λ)`, `B_H` draws `(pk, sk) ←R G`, runs `A` on `(params', (Λ, pk))` against the signer
`hsEmu` it simulates, and outputs the post-processing of the queried messages and `A`'s output. -/
def HReductionLaw (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1) (B : Machine) : Prop :=
  ∃ post : List Bool → List (List Bool) → List Bool → PMF (List Bool), PostH pH hI post ∧
    ∀ Λ ∈ (CRHash.setup pH hI).support,
      B.run (encodeTuple [CRHash.paramsWord pH, Λ]) =
        (Signature.keyGen pS s).bind fun k =>
          (A.runWith (hsEmu pS pH s hI Λ k.2) (advInput secBits pH Λ k.1) []).bind fun r =>
            post Λ (r.2.map Prod.fst) r.1

/-! ### Game 0 and the split of a winning forgery -/

/-- The outcome of the joint experiment: `Λ`, the keys of `S`, and `A`'s output with the signed
pairs of `S'`. -/
abbrev JOut := List Bool × (List Bool × List Bool) × (List Bool × List (List Bool × List Bool))

/-- **The joint experiment**: `Λ ←R P`, `(pk, sk) ←R G`, and `A` on `(params', (Λ, pk))` against
`hsEmu`. -/
noncomputable def joint (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1) : PMF JOut :=
  (CRHash.setup pH hI).bind fun Λ => (Signature.keyGen pS s).bind fun k =>
    (A.runWith (hsEmu pS pH s hI Λ k.2) (advInput secBits pH Λ k.1) []).map fun r => (Λ, k, r)

/-- The system parameter of an outcome of the joint experiment comes from `P`. -/
theorem joint_support {secBits : ℕ} {A : Machine 1} {x : JOut}
    (hx : x ∈ (joint secBits pS pH s hI A).support) :
    x.1 ∈ (CRHash.setup pH hI).support ∧ x.2.1 ∈ (Signature.keyGen pS s).support := by
  unfold joint at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨Λ, hΛ, hx⟩ := hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨k, hk, hx⟩ := hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨r, _, rfl⟩ := hx
  exact ⟨hΛ, hk⟩

/-- `A` wins: its output is a pair `(m, σ)` with `m ∈ M'`, `V(pk, H(Λ, m), σ) = accept` and `m`
not queried. -/
def EvA (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (x : JOut) : Prop :=
  ∃ m σ, decodeArgs 2 x.2.2.1 = some [m, σ] ∧ CRHash.IsMsg pH m ∧
    verFn pS s x.2.1.1 (hashFn pH hI x.1 m) σ = [true] ∧ m ∉ x.2.2.2.map Prod.fst

/-- `(H(Λ, m), σ)` is a winning forgery against `S`: accepted, with a digest not signed. -/
def EvS (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (x : JOut) : Prop :=
  ∃ m σ, decodeArgs 2 x.2.2.1 = some [m, σ] ∧ CRHash.IsMsg pH m ∧
    verFn pS s x.2.1.1 (hashFn pH hI x.1 m) σ = [true] ∧
    hashFn pH hI x.1 m ∉ (hashLog pH hI x.1 x.2.2.2).map Prod.fst

/-- A queried message collides with the forged message. -/
def EvH (pH : CRHash.Params) (hI : Impl CRHash.sig) (x : JOut) : Prop :=
  ∃ m σ, decodeArgs 2 x.2.2.1 = some [m, σ] ∧ CRHash.IsMsg pH m ∧
    ∃ mi ∈ x.2.2.2.map Prod.fst, IsColl pH hI x.1 mi m

/-- **A winning forgery is a forgery against `S` or gives a collision.** -/
theorem wins_split (x : JOut) (hA : EvA pS pH s hI x) : EvS pS pH s hI x ∨ EvH pH hI x := by
  obtain ⟨m, σ, hdec, hm, hv, hnew⟩ := hA
  by_cases hh : hashFn pH hI x.1 m ∈ (hashLog pH hI x.1 x.2.2.2).map Prod.fst
  · right
    refine ⟨m, σ, hdec, hm, ?_⟩
    unfold hashLog at hh
    simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_apply,
      decide_eq_true_eq] at hh
    obtain ⟨y, ⟨hy, hyM⟩, hyh⟩ := hh
    refine ⟨y.1, List.mem_map.mpr ⟨y, hy, rfl⟩, hyM, hm, ?_, hyh⟩
    rintro rfl
    exact hnew (List.mem_map.mpr ⟨y, hy, rfl⟩)
  · exact Or.inl ⟨m, σ, hdec, hm, hv, hh⟩

/-- **Game 0**: the attack game against `S'` is the joint experiment followed by `V'`. -/
theorem forgeExp_eq (h : IsHashSignImpl secBits pS pH s hI impl) (A : Machine 1) :
    Signature.forgeExp (params secBits pH) impl none A =
      (joint secBits pS pH s hI A).bind fun x =>
        match decodeArgs 2 x.2.2.1 with
        | some [m, σ] =>
          (Signature.verify (params secBits pH) impl (encodeTuple [x.1, x.2.1.1]) m σ).map
            fun v => (some (m, σ), x.2.2.2, v)
        | _ => PMF.pure (none, x.2.2.2, []) := by
  unfold Signature.forgeExp joint
  rw [h.1, keyGenLaw]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun Λ hΛ => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [signOracle_eq h hΛ hk]
  rfl

/-- `SIGadv[A, S'] ≤ Pr[EvA]`. -/
theorem advA_le (h : IsHashSignImpl secBits pS pH s hI impl) (A : Machine 1) :
    prob (Signature.forgeExp (params secBits pH) impl none A) (Signature.Wins (params secBits pH))
      ≤ prob (joint secBits pS pH s hI A) (EvA pS pH s hI) := by
  rw [forgeExp_eq h A]
  refine prob_bind_le _ _ _ _ fun x hx y hy hW => ?_
  rcases hdec : decodeArgs 2 x.2.2.1 with _ | ⟨_ | ⟨m, _ | ⟨σ, _ | ⟨_, _⟩⟩⟩⟩
  all_goals simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hy
  all_goals try (subst hy; exact hW.elim)
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨hm, hacc, hnew⟩ := hW
  have hm' : CRHash.IsMsg pH m := hm
  rw [h.2.2 x.1 (joint_support hx).1 x.2.1 (joint_support hx).2 m σ hm', verLaw] at hv
  split_ifs at hv with hcap
  swap
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact absurd hacc (by simp)
  rw [hash_eq, PMF.pure_bind, verify_eq, PMF.support_pure, Set.mem_singleton_iff] at hv
  refine ⟨m, σ, hdec, hm', ?_, hnew⟩
  rw [← hv]
  exact hacc

/-- `Pr[EvS] ≤ SIGadv[B_S, S]` for a `B_S` with the reduction law. -/
theorem evS_le (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) (A B : Machine 1)
    (hB : SReductionLaw secBits pS pH s hI A B) :
    prob (joint secBits pS pH s hI A) (EvS pS pH s hI) ≤
      prob (Signature.forgeExp pS s none B) (Signature.Wins pS) := by
  obtain ⟨post, hpost, hrun⟩ := hB
  have hexp : Signature.forgeExp pS s none B =
      (joint secBits pS pH s hI A).bind fun x =>
        ((post x.1 x.2.2.1).map fun w => (w, hashLog pH hI x.1 x.2.2.2)).bind fun r =>
          match decodeArgs 2 r.1 with
          | some [m, σ] => (Signature.verify pS s x.2.1.1 m σ).map fun v => (some (m, σ), r.2, v)
          | _ => PMF.pure (none, r.2, []) := by
    unfold Signature.forgeExp joint
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by rw [hrun k hk]]
    simp only [PMF.bind_bind]
    rw [PMF.bind_comm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun Λ hΛ => ?_
    refine congrArg _ (funext fun k => ?_)
    rw [sRun_eq hwd hd hΛ, PMF.bind_map, PMF.bind_map]
    rfl
  rw [hexp]
  refine prob_le_bind _ _ _ _ fun x hx hS y hy => ?_
  obtain ⟨m, σ, hdec, hm, hv, hnew⟩ := hS
  have hw : x.2.2.1 = encodeTuple [m, σ] := (decodeArgs_some hdec).2.symm
  rw [hw, hpost x.1 m σ hm, PMF.pure_map, PMF.pure_bind] at hy
  simp only [decodeArgs_pair] at hy
  rw [verify_eq, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨hashFn_isMsg hwd hd (joint_support hx).1 hm, hv, hnew⟩

/-- A collision is found surely. -/
theorem isCollision_eq {Λ a b : List Bool} (hc : IsColl pH hI Λ a b) :
    CRHash.isCollision pH hI Λ a b = PMF.pure true := by
  unfold CRHash.isCollision
  rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1⟩, hash_eq, hash_eq, PMF.pure_bind, PMF.pure_map, hc.2.2.2]
  simp

/-- `Pr[EvH] ≤ CRadv[B_H, H]` for a `B_H` with the reduction law. -/
theorem evH_le (A : Machine 1) (B : Machine) (hB : HReductionLaw secBits pS pH s hI A B) :
    prob (joint secBits pS pH s hI A) (EvH pH hI) ≤
      prob (CRHash.crExp pH hI B) fun w => w = true := by
  obtain ⟨post, hpost, hrun⟩ := hB
  have hexp : CRHash.crExp pH hI B =
      (joint secBits pS pH s hI A).bind fun x =>
        (post x.1 (x.2.2.2.map Prod.fst) x.2.2.1).bind fun out =>
          match decodeArgs 2 out with
          | some [m₀, m₁] => CRHash.isCollision pH hI x.1 m₀ m₁
          | _ => PMF.pure false := by
    unfold CRHash.crExp joint
    simp only [PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun Λ hΛ => ?_
    rw [hrun Λ hΛ]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  rw [hexp]
  refine prob_le_bind _ _ _ _ fun x _ hH y hy => ?_
  obtain ⟨m, σ, hdec, hm, hcoll⟩ := hH
  have hw : x.2.2.1 = encodeTuple [m, σ] := (decodeArgs_some hdec).2.symm
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨w, hw', hy⟩ := hy
  rw [hw] at hw'
  obtain ⟨a, b, rfl, hab⟩ := hpost x.1 m σ _ hm hcoll w hw'
  simp only [decodeArgs_pair, isCollision_eq hab, PMF.support_pure,
    Set.mem_singleton_iff] at hy
  exact hy

/-- **Theorem 13.1**: `SIGadv[A, S'] ≤ SIGadv[B_S, S] + CRadv[B_H, H]` for every `B_S` and `B_H`
with the reduction laws. -/
theorem advantage_le (h : IsHashSignImpl secBits pS pH s hI impl)
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) (A BS : Machine 1) (BH : Machine)
    (hBS : SReductionLaw secBits pS pH s hI A BS) (hBH : HReductionLaw secBits pS pH s hI A BH) :
    prob (Signature.forgeExp (params secBits pH) impl none A) (Signature.Wins (params secBits pH))
      ≤ prob (Signature.forgeExp pS s none BS) (Signature.Wins pS) +
        prob (CRHash.crExp pH hI BH) (fun w => w = true) :=
  (advA_le h A).trans <|
    (prob_le_add _ _ _ _ fun x _ hx => wins_split x hx).trans
      (add_le_add (evS_le hwd hd A BS hBS) (evH_le A BH hBH))

/-- `2^λ · R ≤ 2^L` gives `2^λ · (cost B / 2^L) ≤ R · …`: the bits arithmetic of one term. -/
theorem term_le {secBits L R : ℕ} {P cB cA : ℝ} (hR : (2 : ℝ) ^ (secBits + 1) * R ≤ 2 ^ L)
    (hP : 0 ≤ P) (hwin : (2 : ℝ) ^ L * P ≤ cB) (hc : cB ≤ R * cA) (hA : 0 ≤ cA) :
    2 * ((2 : ℝ) ^ secBits * P) ≤ cA := by
  by_cases hR0 : (R : ℝ) = 0
  · have : cB ≤ 0 := by rw [hR0, zero_mul] at hc; exact hc
    have h2 : (2 : ℝ) ^ L * P ≤ 0 := hwin.trans this
    have hpos : (0 : ℝ) < 2 ^ L := by positivity
    have hP0 : P = 0 := by
      refine le_antisymm ?_ hP
      by_contra hc'
      have := mul_pos hpos (not_le.mp hc')
      linarith
    rw [hP0, mul_zero, mul_zero]
    exact hA
  · have hRpos : (0 : ℝ) < R := lt_of_le_of_ne (Nat.cast_nonneg R) (Ne.symm hR0)
    have key : 2 * ((2 : ℝ) ^ secBits * P) * R ≤ cA * R := by
      calc 2 * ((2 : ℝ) ^ secBits * P) * R = ((2 : ℝ) ^ (secBits + 1) * R) * P := by ring
        _ ≤ 2 ^ L * P := mul_le_mul_of_nonneg_right hR hP
        _ ≤ cB := hwin
        _ ≤ R * cA := hc
        _ = cA * R := by ring
    exact le_of_mul_le_mul_right key hRpos

/-- **Security of `S'`, given the reductions.** If `S` is secure with `λ_S` bits, `H` is
collision resistant with `λ_H` bits and well defined with digests that are messages of `S`, and
every adversary `A` of `S'` has reductions `B_S`, `B_H` with the reduction laws and
`cost B_S ≤ R_S · cost A`, `cost B_H ≤ R_H · cost A`, then `S'` is secure with `λ` bits as soon
as `2^(λ+1) · R_S ≤ 2^λ_S` and `2^(λ+1) · R_H ≤ 2^λ_H`. -/
theorem secure_of_reductions (h : IsHashSignImpl secBits pS pH s hI impl)
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH)
    (hS : Signature.Secure pS s) (hH : CRHash.CollisionResistant pH hI) (RS RH : ℕ)
    (hRS : 2 ^ (secBits + 1) * RS ≤ 2 ^ pS.secBits) (hRH : 2 ^ (secBits + 1) * RH ≤ 2 ^ pH.secBits)
    (hred : ∀ A : Machine 1, ∃ BS : Machine 1, ∃ BH : Machine,
      SReductionLaw secBits pS pH s hI A BS ∧ HReductionLaw secBits pS pH s hI A BH ∧
        BS.cost ≤ RS * A.cost ∧ BH.cost ≤ RH * A.cost) :
    Signature.Secure (params secBits pH) impl := by
  intro A
  obtain ⟨BS, BH, hBS, hBH, hcS, hcH⟩ := hred A
  have hle := advantage_le h hwd hd A BS BH hBS hBH
  unfold WinBits
  have hA : (0 : ℝ) ≤ A.cost := Nat.cast_nonneg _
  have t1 := term_le (P := prob (Signature.forgeExp pS s none BS) (Signature.Wins pS))
    (by exact_mod_cast hRS) ENNReal.toReal_nonneg (hS BS) (by exact_mod_cast hcS) hA
  have t2 := term_le (P := prob (CRHash.crExp pH hI BH) (fun w => w = true))
    (by exact_mod_cast hRH) ENNReal.toReal_nonneg (hH BH) (by exact_mod_cast hcH) hA
  have hsec : (2 : ℝ) ^ (params secBits pH).secBits = 2 ^ secBits := rfl
  rw [hsec]
  calc (2 : ℝ) ^ secBits * prob (Signature.forgeExp (params secBits pH) impl none A)
        (Signature.Wins (params secBits pH))
      ≤ 2 ^ secBits * (prob (Signature.forgeExp pS s none BS) (Signature.Wins pS) +
          prob (CRHash.crExp pH hI BH) (fun w => w = true)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 * (2 ^ secBits * prob (Signature.forgeExp pS s none BS) (Signature.Wins pS)) +
          2 * (2 ^ secBits * prob (CRHash.crExp pH hI BH) (fun w => w = true))) / 2 := by ring
    _ ≤ (A.cost + A.cost) / 2 := by gcongr
    _ = A.cost := by ring

/-- **The `HashSign` scheme is a secure signature**, given the reductions: correctness and
security together (the two propositions of `Foundations.Signature`). -/
theorem signature_of_reductions (h : IsHashSignImpl secBits pS pH s hI impl)
    (hwd : CRHash.WellDefined pH hI) (hd : DigestIsMsg pS pH) (hC : Signature.Correct pS s)
    (hS : Signature.Secure pS s) (hH : CRHash.CollisionResistant pH hI) (RS RH : ℕ)
    (hRS : 2 ^ (secBits + 1) * RS ≤ 2 ^ pS.secBits) (hRH : 2 ^ (secBits + 1) * RH ≤ 2 ^ pH.secBits)
    (hred : ∀ A : Machine 1, ∃ BS : Machine 1, ∃ BH : Machine,
      SReductionLaw secBits pS pH s hI A BS ∧ HReductionLaw secBits pS pH s hI A BH ∧
        BS.cost ≤ RS * A.cost ∧ BH.cost ≤ RH * A.cost) :
    Signature.Correct (params secBits pH) impl ∧ Signature.Secure (params secBits pH) impl :=
  ⟨correct_of_isHashSignImpl h hwd hd hC, secure_of_reductions h hwd hd hS hH RS RH hRS hRH hred⟩

end HashSign

end Foundations
