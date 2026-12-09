import Definitions.Def_Foundations_PRG
import Definitions.Def_Foundations_Impl_OTP
import Definitions.Def_Foundations_Cipher_Perfect
import CslibFrontier.Probability.PMF.Bind

/-!
# The stream cipher of a PRG: the hybrid argument of Theorem 3.1

Boneh–Shoup (v0.6), Section 3.2 (p. 48–52): for a PRG `G` over `({0,1}^ℓ, {0,1}^L)`, the stream
cipher `E = (E, D)` over `({0,1}^ℓ, {0,1}^{≤L}, {0,1}^{≤L})` is

  `E(s, m) := G(s)[0 .. v − 1] ⊕ m`, `D(s, c) := G(s)[0 .. v − 1] ⊕ c` (`|m| = |c| = v`).

Theorem 3.1 (p. 49): if `G` is a secure PRG, `E` is semantically secure; for every adversary `A`
there is an elementary wrapper `B` with `SSadv[A, E] = 2 · PRGadv[B, G]`.

This file is the probabilistic core of the theorem for the primitives `Foundations.PRG`
(`Def_Foundations_PRG`) and `Foundations.Cipher` (`Def_Foundations_Cipher`), for **any**
implementation of the cipher whose algorithms have the laws of the stream cipher
(`IsStreamImpl`); the explicit machines are not built here.

**Parameters.** `params λ ℓ L = {secBits := λ, keyLen := ℓ, msgLens := {0, …, L}}` (messages of
at most `L` bits, as in the book), and `prgParams λ' ℓ L` for the PRG.

**The pad.** `G(s)[0 .. v − 1] ⊕ m = OTP.xorWord m (G(s))` (`xorWord` keeps the length of its
first argument and reads only the first `|m|` bits of the second: `xorWord_take`).

**Main results.**

* `OneShot.bind_runWith_factor`: a generic lemma about oracles that use a secret once: if the
  oracle `O k` answers its first effective query by drawing `r ← ν k` and answering with `O' r`,
  then running any oracle program against `O k` for `k ← μ` is running it against `O' r` for
  `r ← μ.bind ν`. Here: drawing `s` and answering with `G(s) ⊕ m_b` is drawing `r ← G(s)` first.
* `ssExp_eq_hybExp`: Experiment `b` of Attack Game 2.1 against a stream implementation is the
  experiment `hybExp p ρ b A` with the pad `r ← ρ = G(s)` (Game 0 of the proof, for fixed `b`).
* `hybExp_uniform_eq`: with a uniform pad `r ←R {0,1}^L` (Game 1) the two experiments `b = 0, 1`
  have the same law (the variable-length one-time pad; `uniformWord_bind_xorWord`).
* `acceptProb_eq_outputsOne`: a PRG adversary `B` that, on the PRG challenge `r`, outputs `1` with
  the probability that `A` outputs `1` in `hybExp` with the pad `r` (`ReductionLaw`), accepts the
  real and the ideal PRG instance with the probabilities of Game 0 and Game 1.
* `ssAdv_le`: hence `SSadv[A, E] ≤ PRGadv[B₀, G] + PRGadv[B₁, G]` for the wrappers `B_b` of the two
  experiments (the book's `B` picks `b` at random, giving `SSadv = 2 · PRGadv[B, G]`; two wrappers
  with a fixed `b` avoid a random bit and a comparison in the machine, at the price of the sum).
* `semanticallySecure_of_reduction`: **the security bound.** If `G` is well formed and secure with
  `λ'` bits, and every adversary `A` has wrappers `B₀, B₁` with the reduction law and
  `cost B_b ≤ F · cost A`, then the cipher is semantically secure with `λ` bits as soon as
  `2^(λ + 2) · F ≤ 2^λ'`. (From `2^λ' · PRGadv[B_b]² ≤ cost B_b ≤ F · cost A` and
  `SSadv² ≤ 2 (PRGadv[B₀]² + PRGadv[B₁]²)`.)
* `correct_of_isStreamImpl`: a stream implementation of a deterministic PRG is correct.

**Modelling choices.**

* `IsStreamImpl` states the laws of `E` and `D` on keys of `ℓ` bits and messages (ciphertexts) of
  at most `L` bits: `E(k, m)` and `D(k, m)` are the law of `G(k) ⊕ m`. This is the interface to
  explicit machines (built from the machine of `G`), which this file does not construct.
* The reduction is an interface too (`ReductionLaw`): `B_b` on the PRG challenge
  `(params, r)` outputs `[true]` with the probability that `A` outputs `[true]` when its query
  `(m₀, m₁)` is answered with `r ⊕ m_b` (`streamOracle`), malformed and later queries with the
  empty word, as in Attack Game 2.1.
-/

namespace Foundations

open SigabaNeo Cslib

namespace OneShot

variable {Q α : Type}

/-- **One-shot factoring.** Oracles `O k` and `O' r` that answer `[]` once they have answered
(state `true`). At state `false`, `O' r` either answers `[]` without changing state for every `r`,
or answers from a law `g r` and moves to `true`; and `O k` behaves as `O' r` for `r ← ν k`
(for `k` in the support of `μ`). Then running a program against `O k`, `k ← μ`, is running it
against `O' r`, `r ← μ.bind ν`. -/
theorem bind_runWith_factor {K R : Type} (μ : PMF K) (ν : K → PMF R)
    (O : K → Q → StateT Bool PMF (List Bool)) (O' : R → Q → StateT Bool PMF (List Bool))
    (hdone : ∀ k q, O k q true = PMF.pure ([], true))
    (hdone' : ∀ r q, O' r q true = PMF.pure ([], true))
    (hfresh : ∀ q, (∀ r, O' r q false = PMF.pure ([], false)) ∨
      ∃ g : R → PMF (List Bool), ∀ r, O' r q false = (g r).map (fun c => (c, true)))
    (hfac : ∀ k ∈ μ.support, ∀ q, O k q false = (ν k).bind (fun r => O' r q false))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    μ.bind (fun k => ProbOracleComp.runWith (O k) P false) =
      (μ.bind ν).bind (fun r => ProbOracleComp.runWith (O' r) P false) := by
  induction P using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm, PMF.bind_comm (μ.bind ν)]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases hfresh q with h | ⟨g, hg⟩
    · have e' : ∀ r, (O' r q false).bind
          (fun x => ProbOracleComp.runWith (O' r) (cont x.1) x.2) =
          ProbOracleComp.runWith (O' r) (cont []) false := by
        intro r
        erw [h r]
        rw [PMF.pure_bind]
      have e : ∀ k ∈ μ.support, (O k q false).bind
          (fun x => ProbOracleComp.runWith (O k) (cont x.1) x.2) =
          ProbOracleComp.runWith (O k) (cont []) false := by
        intro k hk
        erw [hfac k hk q]
        simp only [h, PMF.bind_const]
        erw [PMF.pure_bind]
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ e]
      simp only [e']
      exact ih []
    · let G : List Bool → PMF (α × Bool) := fun c =>
        ProbOracleComp.runWith (fun _ _ => PMF.pure ([], true)) (cont c) true
      have e' : ∀ r, (O' r q false).bind
          (fun x => ProbOracleComp.runWith (O' r) (cont x.1) x.2) = (g r).bind G := by
        intro r
        erw [hg r]
        rw [PMF.bind_map]
        congr 1
        funext c
        exact runWith_done_congr _ _ (hdone' r) (fun _ => rfl) (cont c)
      have e : ∀ k ∈ μ.support, (O k q false).bind
          (fun x => ProbOracleComp.runWith (O k) (cont x.1) x.2) =
          (ν k).bind (fun r => (g r).bind G) := by
        intro k hk
        erw [hfac k hk q]
        rw [PMF.bind_bind]
        congr 1
        funext r
        erw [hg r]
        rw [PMF.bind_map]
        congr 1
        funext c
        exact runWith_done_congr _ _ (hdone k) (fun _ => rfl) (cont c)
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ e]
      simp only [e']
      rw [PMF.bind_bind]

end OneShot

namespace StreamCipher

open OTP

/-! ### Parameters and the pad -/

/-- The parameters of the stream cipher of a PRG over `({0,1}^ℓ, {0,1}^L)`, at `λ` bits:
keys of `ℓ` bits, messages of at most `L` bits. -/
def params (secBits seedLen outLen : ℕ) : Cipher.Params :=
  { secBits := secBits, keyLen := seedLen, msgLens := Finset.range (outLen + 1) }

/-- The parameters of the PRG, at `λ'` bits. -/
def prgParams (secBits seedLen outLen : ℕ) : PRG.Params :=
  { secBits := secBits, seedLen := seedLen, outLen := outLen }

theorem isMsg_params {secBits seedLen outLen : ℕ} {m : List Bool} :
    Cipher.IsMsg (params secBits seedLen outLen) m ↔ m.length ≤ outLen := by
  simp [Cipher.IsMsg, HasLen, params]

/-- `xorWord m r` reads only the first `|m|` bits of `r`. -/
theorem xorWord_take (a b : List Bool) : xorWord a (b.take a.length) = xorWord a b := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, List.take_succ_cons, xorWord_cons, List.headD_cons,
        List.tail_cons]
      rw [ih ys]

/-- **The variable-length one-time pad**: for `r ←R {0,1}^L` and `|m| ≤ L`, `r[0 .. |m| − 1] ⊕ m`
is uniform in `{0,1}^|m|`. -/
theorem uniformWord_bind_xorWord (L : ℕ) (m : List Bool) (hm : m.length ≤ L) :
    (uniformWord L).bind (fun r => PMF.pure (xorWord m r)) = uniformWord m.length := by
  rw [show (fun r => PMF.pure (xorWord m r)) = PMF.pure ∘ (fun r => xorWord m r) from rfl,
    PMF.bind_pure_comp]
  have h1 : (fun r => xorWord m r) = (fun r => xorWord m r) ∘ List.take m.length := by
    funext r; exact (xorWord_take m r).symm
  rw [h1, ← PMF.map_comp, uniformWord, BitString.uniformList_take hm]
  have h2 : (BitString.uniformList m.length).map (fun r => xorWord m r) =
      (BitString.uniformList m.length).map (fun r => xorWord r m) := by
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [Function.comp_apply]
    rw [xorWord_comm m r (BitString.length_of_mem_support_uniformList hr).symm]
  rw [h2]
  exact BitString.uniformList_map_of_bijective _ (xorWord_right_bijective m)
    (fun r => length_xorWord r m) _

/-! ### Stream implementations -/

/-- **The laws of the stream cipher.** On every key of `ℓ` bits, `E(k, m)` (for messages) and
`D(k, c)` (for words of at most `L` bits) are the law of `G(k) ⊕ m`, resp. `G(k) ⊕ c`. -/
def IsStreamImpl (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) : Prop :=
  ∀ k : List Bool, k.length = p.keyLen →
    (∀ m, Cipher.IsMsg p m → Cipher.enc p impl k m = (PRG.gen pG g k).map (xorWord m)) ∧
    (∀ c : List Bool, c.length ≤ pG.outLen →
      Cipher.dec p impl k c = (PRG.gen pG g k).map (xorWord c))

/-- **Correctness**: a stream implementation of a well-formed deterministic PRG (`G(k)` a point
mass) is correct, when messages have at most `L` bits. -/
theorem correct_of_isStreamImpl (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) (h : IsStreamImpl p pG g impl) (hWF : PRG.WellFormed pG g)
    (hkey : p.keyLen = pG.seedLen) (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen)
    (hdet : ∀ k, ∃ r, PRG.gen pG g k = PMF.pure r) : Cipher.Correct p impl := by
  intro k m hk hm
  obtain ⟨r, hr⟩ := hdet k
  have hrl : r.length = pG.outLen :=
    hWF k (hk.trans hkey) r (by rw [hr]; exact PMF.mem_support_pure_iff _ _ |>.mpr rfl)
  have hml := hmsg m hm
  unfold Cipher.decryptLaw
  rw [(h k hk).1 m hm, hr, PMF.pure_map, PMF.pure_bind,
    (h k hk).2 _ (by rw [length_xorWord]; exact hml), hr, PMF.pure_map, xorWord_xorWord_right]
  exact PMF.pure_apply_self m

/-! ### The hybrid experiments -/

/-- The challenger of the hybrids, with the pad `r`: the first well-formed query `(m₀, m₁)` is
answered with `r[0 .. v − 1] ⊕ m_b`; the state records whether it was answered. -/
noncomputable def streamOracle (p : Cipher.Params) (b : Bool) (r : List Bool) :
    Fin 1 × List Bool → StateT Bool PMF (List Bool) := fun q done =>
  if done then PMF.pure ([], done) else
    match decodeArgs 2 q.2 with
    | some [m₀, m₁] =>
      if Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length then
        PMF.pure (xorWord (if b then m₁ else m₀) r, true)
      else PMF.pure ([], done)
    | _ => PMF.pure ([], done)

/-- The hybrid experiment with the pad `r ← ρ`: Game 0 of the proof for `ρ = G(s)`, Game 1 for a
uniform `ρ`, each for the fixed bit `b`. -/
noncomputable def hybExp (p : Cipher.Params) (ρ : PMF (List Bool)) (b : Bool) (A : Machine 1) :
    PMF (List Bool × Bool) :=
  ρ.bind fun r => A.runWith (streamOracle p b r) (Cipher.paramsWord p) false

/-- The answer of `streamOracle` to a query, by cases on the query (no-op, or one answer). -/
theorem streamOracle_fresh (p : Cipher.Params) (q : Fin 1 × List Bool) :
    (∀ b r, streamOracle p b r q false = PMF.pure ([], false)) ∨
      ∃ m₀ m₁ : List Bool, (Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length) ∧
        decodeArgs 2 q.2 = some [m₀, m₁] ∧
        ∀ b r, streamOracle p b r q false = PMF.pure (xorWord (if b then m₁ else m₀) r, true) := by
  rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
  · exact Or.inl fun b r => by simp [streamOracle, hq]
  · exact Or.inl fun b r => by simp [streamOracle, hq]
  · exact Or.inl fun b r => by simp [streamOracle, hq]
  · by_cases hv : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
    · exact Or.inr ⟨m₀, m₁, hv, rfl, fun b r => by simp [streamOracle, hq, hv]⟩
    · exact Or.inl fun b r => by simp [streamOracle, hq, hv]
  · exact Or.inl fun b r => by simp [streamOracle, hq]

/-- **Game 0**: Experiment `b` of Attack Game 2.1 against a stream implementation is the hybrid
with the pad `G(s)`, `s ←R {0,1}^ℓ`. -/
theorem ssExp_eq_hybExp (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) (h : IsStreamImpl p pG g impl) (b : Bool) (A : Machine 1) :
    Cipher.ssExp p impl b A =
      hybExp p ((uniformWord p.keyLen).bind (PRG.gen pG g)) b A := by
  unfold Cipher.ssExp hybExp Machine.runWith
  refine OneShot.bind_runWith_factor (uniformWord p.keyLen) (PRG.gen pG g)
    (fun k => Cipher.ssOracle p impl b k) (fun r => streamOracle p b r)
    (fun k q => by simp [Cipher.ssOracle]) (fun r q => by simp [streamOracle]) (fun q => ?_)
    (fun k hk q => ?_) _
  · rcases streamOracle_fresh p q with h0 | ⟨m₀, m₁, -, -, h1⟩
    · exact Or.inl fun r => h0 b r
    · exact Or.inr ⟨fun r => PMF.pure (xorWord (if b then m₁ else m₀) r), fun r => by
        rw [h1 b r, PMF.pure_map]⟩
  · have hk' : k.length = p.keyLen := BitString.length_of_mem_support_uniformList hk
    show _ = (PRG.gen pG g k).bind (fun r => streamOracle p b r q false)
    rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    · simp [Cipher.ssOracle, streamOracle, hq]
    · simp [Cipher.ssOracle, streamOracle, hq]
    · simp [Cipher.ssOracle, streamOracle, hq]
    · by_cases hv : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
      · have hm : Cipher.IsMsg p (if b then m₁ else m₀) := by
          cases b <;> simp [hv.1, hv.2.1]
        have e1 : Cipher.ssOracle p impl b k q false =
            (Cipher.enc p impl k (if b then m₁ else m₀)).map (fun c => (c, true)) := by
          simp [Cipher.ssOracle, hq, hv]
        have e2 : ∀ r, streamOracle p b r q false =
            PMF.pure (xorWord (if b then m₁ else m₀) r, true) := by
          intro r; simp [streamOracle, hq, hv]
        rw [e1, (h k hk').1 _ hm, PMF.map_comp]
        simp only [e2]
        rw [← PMF.bind_pure_comp]
        rfl
      · simp [Cipher.ssOracle, streamOracle, hq, hv]
    · simp [Cipher.ssOracle, streamOracle, hq]

/-- **Game 1**: with a uniform pad of `L` bits, and messages of at most `L` bits, the two hybrids
have the same law. -/
theorem hybExp_uniform_eq (p : Cipher.Params) (L : ℕ)
    (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ L) (A : Machine 1) :
    hybExp p (uniformWord L) false A = hybExp p (uniformWord L) true A := by
  unfold hybExp Machine.runWith
  refine OneShot.bind_runWith_oneShot (uniformWord L) (fun b r => streamOracle p b r)
    (fun b r q => by simp [streamOracle]) (fun q => ?_) _
  rcases streamOracle_fresh p q with h0 | ⟨m₀, m₁, hv, -, h1⟩
  · exact Or.inl h0
  · refine Or.inr ⟨fun b r => PMF.pure (xorWord (if b then m₁ else m₀) r), fun b r => ?_, ?_⟩
    · rw [h1 b r, PMF.pure_map]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [uniformWord_bind_xorWord L m₀ (hmsg m₀ hv.1),
        uniformWord_bind_xorWord L m₁ (hmsg m₁ hv.2.1), hv.2.2]

/-! ### The reduction -/

/-- **The law of a wrapper** `B` of `A` for the bit `b`: on the PRG challenge `(params, r)` with
`|r| = L`, `B` outputs `[true]` with the probability that `A` outputs `[true]` against the
challenger with the pad `r`. -/
def ReductionLaw (p : Cipher.Params) (pG : PRG.Params) (A : Machine 1) (b : Bool) (B : Machine) :
    Prop :=
  ∀ r : List Bool, r.length = pG.outLen →
    B.run (PRG.challengeWord pG r) [true] =
      (A.runWith (streamOracle p b r) (Cipher.paramsWord p) false).toOuterMeasure
        {x | x.1 = [true]}

/-- A wrapper with the reduction law accepts a challenge drawn from `ρ.map (challengeWord)` with
the probability that `A` outputs `1` in the hybrid with the pad `ρ`. -/
theorem acceptProb_eq_outputsOne (p : Cipher.Params) (pG : PRG.Params) (A : Machine 1) (b : Bool)
    (B : Machine) (hB : ReductionLaw p pG A b B) (ρ : PMF (List Bool))
    (hρ : ∀ r ∈ ρ.support, r.length = pG.outLen) :
    B.acceptProb (ρ.map (PRG.challengeWord pG)) = outputsOne (hybExp p ρ b A) := by
  unfold Machine.acceptProb outputsOne prob hybExp
  congr 1
  rw [PMF.bind_map, PMF.bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun r => ?_
  by_cases hr : r ∈ ρ.support
  · rw [Function.comp_apply, hB r (hρ r hr)]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hr, zero_mul, zero_mul]

/-- The PRG's real instance is the challenge of the pad `G(s)`. -/
theorem realInstance_eq (pG : PRG.Params) (g : Impl PRG.sig) :
    PRG.realInstance pG g =
      ((uniformWord pG.seedLen).bind (PRG.gen pG g)).map (PRG.challengeWord pG) := by
  unfold PRG.realInstance
  rw [PMF.map_bind]

/-- **The hybrid argument**: `SSadv[A, E] ≤ PRGadv[B₀, G] + PRGadv[B₁, G]`. -/
theorem ssAdv_le (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) (h : IsStreamImpl p pG g impl) (hWF : PRG.WellFormed pG g)
    (hkey : p.keyLen = pG.seedLen) (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen)
    (A : Machine 1) (B : Bool → Machine) (hB : ∀ b, ReductionLaw p pG A b (B b)) :
    |outputsOne (Cipher.ssExp p impl false A) - outputsOne (Cipher.ssExp p impl true A)| ≤
      |(B false).acceptProb (PRG.realInstance pG g) - (B false).acceptProb (PRG.idealInstance pG)| +
      |(B true).acceptProb (PRG.realInstance pG g) - (B true).acceptProb (PRG.idealInstance pG)| := by
  have hreal : ∀ r ∈ ((uniformWord pG.seedLen).bind (PRG.gen pG g)).support,
      r.length = pG.outLen := by
    intro r hr
    obtain ⟨s, hs, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    exact hWF s (BitString.length_of_mem_support_uniformList hs) r hr
  have hideal : ∀ r ∈ (uniformWord pG.outLen).support, r.length = pG.outLen :=
    fun r hr => BitString.length_of_mem_support_uniformList hr
  have e : ∀ b, (B b).acceptProb (PRG.realInstance pG g) =
      outputsOne (Cipher.ssExp p impl b A) := by
    intro b
    rw [realInstance_eq, acceptProb_eq_outputsOne p pG A b (B b) (hB b) _ hreal,
      ssExp_eq_hybExp p pG g impl h b A, hkey]
  have e' : ∀ b, (B b).acceptProb (PRG.idealInstance pG) =
      outputsOne (hybExp p (uniformWord pG.outLen) b A) := by
    intro b
    exact acceptProb_eq_outputsOne p pG A b (B b) (hB b) _ hideal
  rw [e, e, e', e', hybExp_uniform_eq p pG.outLen hmsg A]
  have := abs_sub_le (outputsOne (Cipher.ssExp p impl false A))
    (outputsOne (hybExp p (uniformWord pG.outLen) true A))
    (outputsOne (Cipher.ssExp p impl true A))
  rw [abs_sub_comm (outputsOne (hybExp p (uniformWord pG.outLen) true A))] at this
  exact this

/-- `(a + b)² ≤ 2 (a² + b²)`, for the square of the sum of two advantages. -/
theorem sq_le_of_abs_le_add {d a b : ℝ} (h : |d| ≤ |a| + |b|) : d ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h1 : d ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) h 2
  have h2 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  linarith

/-- **Theorem 3.1, given the wrappers.** If `G` is well formed and secure with `λ'` bits, and every
adversary `A` has wrappers `B₀, B₁` with the reduction law and `cost B_b ≤ F · cost A`, then the
stream implementation is semantically secure with `λ` bits whenever `2^(λ + 2) · F ≤ 2^λ'`. -/
theorem semanticallySecure_of_reduction (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) (h : IsStreamImpl p pG g impl) (hWF : PRG.WellFormed pG g)
    (hSec : PRG.Secure pG g) (hkey : p.keyLen = pG.seedLen)
    (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen) (F : ℕ)
    (hF : 2 ^ (p.secBits + 2) * F ≤ 2 ^ pG.secBits)
    (hred : ∀ A : Machine 1, ∃ B : Bool → Machine,
      (∀ b, ReductionLaw p pG A b (B b)) ∧ ∀ b, (B b).cost ≤ F * A.cost) :
    Cipher.SemanticallySecure p impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hadv := ssAdv_le p pG g impl h hWF hkey hmsg A B hB
  set a₀ := (B false).acceptProb (PRG.realInstance pG g) -
    (B false).acceptProb (PRG.idealInstance pG)
  set a₁ := (B true).acceptProb (PRG.realInstance pG g) -
    (B true).acceptProb (PRG.idealInstance pG)
  set d := outputsOne (Cipher.ssExp p impl false A) - outputsOne (Cipher.ssExp p impl true A)
  have hd := sq_le_of_abs_le_add hadv
  have hs : ∀ b, (2 : ℝ) ^ pG.secBits *
      ((B b).acceptProb (PRG.realInstance pG g) - (B b).acceptProb (PRG.idealInstance pG)) ^ 2 ≤
      F * A.cost := by
    intro b
    have h1 := hSec (B b)
    unfold IndistBits at h1
    exact h1.trans (by exact_mod_cast hc b)
  have hs0 := hs false
  have hs1 := hs true
  have hF' : (2 : ℝ) ^ p.secBits * 4 * F ≤ 2 ^ pG.secBits := by
    have := (Nat.cast_le (α := ℝ)).mpr hF
    push_cast at this
    rw [pow_add] at this
    linarith
  have hFpos : (0 : ℝ) < F := by
    have h1 : 1 ≤ (B false).cost := Machine.one_le_cost _
    have h2 := (hc false)
    have : 0 < F * A.cost := by omega
    exact_mod_cast Nat.pos_of_mul_pos_right this
  unfold IndistBits
  -- `2^λ · 4F · a_b² ≤ 2^λ' · a_b² ≤ F · cost A`, so `2^λ · a_b² ≤ cost A / 4`.
  have k0 : (2 : ℝ) ^ p.secBits * a₀ ^ 2 * (4 * F) ≤ F * A.cost := by
    have := mul_le_mul_of_nonneg_right hF' (sq_nonneg a₀)
    nlinarith
  have k1 : (2 : ℝ) ^ p.secBits * a₁ ^ 2 * (4 * F) ≤ F * A.cost := by
    have := mul_le_mul_of_nonneg_right hF' (sq_nonneg a₁)
    nlinarith
  have k0' : (2 : ℝ) ^ p.secBits * a₀ ^ 2 * 4 ≤ A.cost := by
    have : (2 : ℝ) ^ p.secBits * a₀ ^ 2 * 4 * F ≤ A.cost * F := by linarith
    exact le_of_mul_le_mul_right this hFpos
  have k1' : (2 : ℝ) ^ p.secBits * a₁ ^ 2 * 4 ≤ A.cost := by
    have : (2 : ℝ) ^ p.secBits * a₁ ^ 2 * 4 * F ≤ A.cost * F := by linarith
    exact le_of_mul_le_mul_right this hFpos
  have hpow : (0 : ℝ) ≤ 2 ^ p.secBits := by positivity
  calc (2 : ℝ) ^ p.secBits * d ^ 2 ≤ 2 ^ p.secBits * (2 * (a₀ ^ 2 + a₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left hd hpow
    _ ≤ A.cost := by linarith

end StreamCipher

end Foundations
