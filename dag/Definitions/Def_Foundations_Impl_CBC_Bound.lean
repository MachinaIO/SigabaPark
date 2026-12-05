import Definitions.Def_Foundations_Impl_CBC_Games
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

/-!
# CBC mode with a random IV: Boneh–Shoup Theorem 5.4

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 5.4.3, **Theorem 5.4**
(p. 195): if `E = (E, D)` is a secure block cipher over `(K, X)`, `X = {0,1}^n`, `N = 2^n`
super-poly, then for every poly-bounded `ℓ ≥ 1` the CBC cipher `E'` (random IV) is CPA secure; for
every CPA adversary `A` making at most `Q` queries there is an elementary wrapper `B` with

  `CPAadv[A, E'] ≤ 2Q²ℓ²/N + 2 · BCadv[B, E]`   (5.22).

This file proves the theorem for the primitives `Foundations.BlockCipher`
(`Def_Foundations_BlockCipher`) and `Foundations.CPACipher` (`Def_Foundations_CPACipher`), for
**any** cipher implementation whose algorithms have the laws of CBC mode over the block cipher
(`IsCBCImpl`) and **any** block-cipher adversaries with the law of the book's `B`
(`ReductionLaw`). The explicit machines are the theorem nodes `Foundations.CBC.impl_exists` and
`Foundations.CBC.reduction_exists`.

**Parameters.** `params λ κ n ℓ` (= `CTR.params λ κ n ℓ`): keys of `κ` bits (the block cipher's),
messages `X^{≤ℓ}`, the words of `j · n` bits for `j ≤ ℓ`; `PRPSwitch.bcParams λ' κ n` for `E`.
The ciphertext `c[0], …, c[v]` is the word `c[0] ‖ … ‖ c[v]` of `(v + 1) · n` bits.

## Main results

* `cpaAdv_le` (**(5.22)**): `CPAadv[A, E'] ≤ BCadv[B₀, E] + BCadv[B₁, E] +
  2 · (2 C(ℓT, 2) + ℓT · ℓ) / 2^n` with `T = A.time`; the last term is at most `2(T²ℓ² + Tℓ²)/N`,
  the book's `2Q²ℓ²/N` up to the lower-order `2Tℓ²/N`. The four hybrids: the block cipher
  (`outputsOne_real`), a random permutation (`outputsOne_ideal`), a random function (the switching
  lemma, `perm_fun_le`), the lazy table (`fun_eq_lazy`), fresh answers (Difference Lemma with the
  repetition bound `fresh_bad_le`), which do not depend on `b` (`fresh_indep`); see
  `Def_Foundations_Impl_CBC_Games`.
* `cpaSecure_of_reduction`, `secure_params` (**Theorem 5.4 in bits**): if `E` is a correct block
  cipher secure with `λ'` bits and every `A` has wrappers `B₀, B₁` with the reduction law and
  `cost B_b ≤ R · cost A`, then `E'` is CPA secure with `λ` bits as soon as
  `2^(λ + 4) · R ≤ 2^λ'` and `2^(4λ + 17) · ℓ⁴ ≤ 2^(2n)`.
* `correct_of_isCBCImpl`, `correct_params`: an implementation with the laws of CBC mode over a
  correct block cipher is correct (`D(k, E(k, x)) = x` undoes each chaining step).
* `enc_pure`: `E(k, x)` is a point mass for every block-cipher implementation (`E` is
  deterministic).

## The bound in bits (honest losses)

With `c = cost A`, `d = CPAadv`, `a_b = BCadv[B_b, E]` and `s` the last term: `d ≤ |a₀| + |a₁| + s`,
so `d² ≤ 3 (a₀² + a₁² + s²)` and it suffices that `9 · 2^λ · a_b² ≤ c` and `9 · 2^λ · s² ≤ c`. The
first follows from `2^λ' a_b² ≤ cost B_b ≤ R c` and `2^(λ+4) R ≤ 2^λ'`. For the second, if
`c ≥ 9 · 2^λ` then `2^λ d² ≤ 2^λ ≤ c`; otherwise `T ≤ c`, `s ≤ 4c²ℓ²/2^n`, and
`9 · 2^λ · 16 c⁴ℓ⁴/2^(2n) ≤ c` since `144 · 2^λ c³ ℓ⁴ < 144 · 729 · 2^(4λ) ℓ⁴ ≤ 2^(4λ + 17) ℓ⁴ ≤
2^(2n)`. So `E'` has `min(λ' − 4 − ⌈log₂ R⌉, ⌊(2n − 4 log₂ ℓ − 17)/4⌋)` bits: the birthday bound
`c²ℓ²/N` in the squared-advantage measure of `IndistBits`.

## Modelling choices

* The book's `Q` is not a parameter: the clock bounds the number of queries
  (`Turing.MultiTapePTM.query_bounds_runOracle`), so `Q ≤ A.time ≤ cost A`.
* The book's `B` picks `b` at random (giving `2 · BCadv[B, E]`); here there are two wrappers
  `B₀, B₁` with a fixed bit, giving `BCadv[B₀, E] + BCadv[B₁, E]`. The book passes through the
  PRF advantage of `E` and Theorem 4.4; here the switching lemma is applied to the CBC hybrid
  directly (the substituted program makes at most `ℓT` block queries), with the same terms.
* `ReductionLaw` is the law of `B_b` against the block-cipher challenger for every deterministic
  function `g : {0,1}^n → {0,1}^n` (both `E(k, ·)` and the permutations of Experiment `1` are
  such): `B_b` outputs `[true]` with the probability that `A` does against the CBC challenger built
  on `g`.
* The repetition event `Z` is bounded query by query: the `v ≤ ℓ` inputs of a query repeat one of
  `t` earlier inputs or each other with probability at most `v (t + v)/N ≤ ℓ (t + ℓ)/N`, which gives
  `(ℓT · ℓ + C(ℓT, 2))/N` instead of the book's `Q²ℓ²/2N`.
-/

namespace Foundations.CBC

open SigabaNeo Cslib OTP
open scoped ENNReal

/-! ### Parameters and the laws of CBC mode -/

/-- The parameters of the CBC cipher at `λ` bits: keys of `κ` bits (the block cipher's), messages
`X^{≤ℓ}`: words of `j · n` bits, `j ≤ ℓ`. -/
def params (secBits keyLen blockLen maxBlocks : ℕ) : Cipher.Params :=
  CTR.params secBits keyLen blockLen maxBlocks

theorem blocks_of_isMsg {secBits keyLen blockLen maxBlocks : ℕ} {msg : List Bool}
    (h : Cipher.IsMsg (params secBits keyLen blockLen maxBlocks) msg) :
    CTR.blocks blockLen msg ≤ maxBlocks ∧ CTR.blocks blockLen msg * blockLen = msg.length :=
  CTR.blocks_of_isMsg h

/-- **The laws of CBC mode.** On every key of `κ` bits, `E'(k, m)` (for messages) has the law
`encLaw` with `g = E(k, ·)`, and `D'(k, x ‖ c)` (for `x` of `n` bits and `c` of a message's length)
the law `decLaw` with `gInv = D(k, ·)`. -/
def IsCBCImpl (p : Cipher.Params) (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig)
    (impl : Impl Cipher.sig) : Prop :=
  ∀ k : List Bool, k.length = p.keyLen →
    (∀ msg, Cipher.IsMsg p msg →
      Cipher.enc p impl k msg = encLaw pB.blockLen (BlockCipher.enc pB bc k) msg) ∧
    (∀ x c : List Bool, x.length = pB.blockLen → Cipher.IsMsg p c →
      Cipher.dec p impl k (x ++ c) = decLaw pB.blockLen (BlockCipher.dec pB bc k) x c)

/-! ### `E` is deterministic -/

/-- `E(k, x)` is a point mass, for every block-cipher implementation. -/
theorem enc_pure (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig) (k x : List Bool) :
    ∃ y, BlockCipher.enc pB bc k x = PMF.pure y := by
  obtain ⟨y, hy⟩ := CarterWegmanPoly.run_pure (bc.machine BlockCipher.Alg.enc)
    (bc.deterministic BlockCipher.Alg.enc rfl)
    (encodeTuple (BlockCipher.paramsWord pB :: [k, x]))
  refine ⟨(decodeTuple (BlockCipher.sig BlockCipher.Alg.enc).outputs.length y).getD 0 [], ?_⟩
  unfold BlockCipher.enc out1 Impl.run
  rw [hy]
  simp

theorem detFun_enc (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct pB bc) (k : List Bool) (hk : k.length = pB.keyLen) :
    PRFMAC.DetFun pB.blockLen pB.blockLen (BlockCipher.enc pB bc k) := by
  intro x hx
  obtain ⟨y, hy⟩ := enc_pure pB bc k x
  exact ⟨y, (hC k x hk hx).1 y (by rw [hy]; exact (PMF.mem_support_pure_iff _ _).mpr rfl), hy⟩

/-- `D(k, E(k, x)) = x` as laws, for a correct block cipher. -/
theorem dec_enc (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct pB bc) (k x y : List Bool) (hk : k.length = pB.keyLen)
    (hx : x.length = pB.blockLen) (hy : BlockCipher.enc pB bc k x = PMF.pure y) :
    BlockCipher.dec pB bc k y = PMF.pure x := by
  have h := (hC k x hk hx).2
  rw [BlockCipher.decryptLaw, hy, PMF.pure_bind] at h
  have hs := (PMF.apply_eq_one_iff _ _).mp h
  ext z
  by_cases hz : z = x
  · subst hz; rw [h, PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne _ _ hz, PMF.apply_eq_zero_iff, hs]
    exact hz

/-! ### Correctness -/

/-- The CBC chain of a deterministic function `e`. -/
def chainE (e : List Bool → List Bool) : List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | c, m :: ms => e (xorWord m c) :: chainE e (e (xorWord m c)) ms

theorem chunks_flatten (n : ℕ) : ∀ L : List (List Bool), (∀ x ∈ L, x.length = n) →
    chunks n L.length L.flatten = L
  | [], _ => rfl
  | x :: L, h => by
    have hx := h x List.mem_cons_self
    simp only [List.length_cons, chunks, List.flatten_cons]
    rw [List.take_left' hx, List.drop_left' hx, chunks_flatten n L fun y hy => h y
      (List.mem_cons_of_mem _ hy)]

theorem flatten_chunks (n : ℕ) : ∀ (v : ℕ) (w : List Bool), v * n = w.length →
    (chunks n v w).flatten = w
  | 0, w, h => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by rw [← h, Nat.zero_mul])
    simp [chunks, this]
  | v + 1, w, h => by
    simp only [chunks, List.flatten_cons]
    rw [flatten_chunks n v (w.drop n) (by rw [List.length_drop, ← h, Nat.succ_mul]; omega),
      List.take_append_drop]

theorem length_flatten_of (n : ℕ) : ∀ L : List (List Bool), (∀ x ∈ L, x.length = n) →
    L.flatten.length = L.length * n
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      length_flatten_of n L fun y hy => h y (List.mem_cons_of_mem _ hy), h x List.mem_cons_self]
    ring

theorem chainE_spec (n : ℕ) (g gInv : List Bool → PMF (List Bool)) (e : List Bool → List Bool)
    (hg : ∀ x, x.length = n → g x = PMF.pure (e x)) (he : ∀ x, x.length = n → (e x).length = n)
    (hinv : ∀ x, x.length = n → gInv (e x) = PMF.pure x) :
    ∀ (ms : List (List Bool)) (c : List Bool), (∀ m ∈ ms, m.length = n) → c.length = n →
      chainW g c ms = PMF.pure (chainE e c ms).flatten ∧
      (∀ y ∈ chainE e c ms, y.length = n) ∧ (chainE e c ms).length = ms.length ∧
      decChain gInv c (chainE e c ms) = PMF.pure ms.flatten
  | [], c, _, _ => by simp [chainW, chainE, decChain]
  | m :: ms, c, hms, hc => by
    have hm := hms m List.mem_cons_self
    have hx : (xorWord m c).length = n := by rw [length_xorWord]; exact hm
    obtain ⟨h1, h2, h3, h4⟩ := chainE_spec n g gInv e hg he hinv ms (e (xorWord m c))
      (fun y hy => hms y (List.mem_cons_of_mem _ hy)) (he _ hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [chainW, hg _ hx, PMF.pure_bind, h1, PMF.pure_map]
      simp [chainE]
    · intro y hy
      simp only [chainE, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact he _ hx
      · exact h2 y hy
    · simp [chainE, h3]
    · rw [chainE, decChain, hinv _ hx, PMF.pure_bind, h4, PMF.pure_map,
        xorWord_xorWord_right]
      simp

/-- **Correctness**: an implementation with the laws of CBC mode over a correct block cipher is
correct. -/
theorem correct_of_isCBCImpl (p : Cipher.Params) (pB : BlockCipher.Params)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig) (h : IsCBCImpl p pB bc impl)
    (hC : BlockCipher.Correct pB bc) (hkey : p.keyLen = pB.keyLen)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length) :
    Cipher.Correct p impl := by
  intro k msg hk hm
  set n := pB.blockLen
  have hk' : k.length = pB.keyLen := hk.trans hkey
  choose e he using fun x => enc_pure pB bc k x
  have hg : ∀ x, x.length = n → BlockCipher.enc pB bc k x = PMF.pure (e x) := fun x _ => he x
  have hel : ∀ x, x.length = n → (e x).length = n := fun x hx =>
    (hC k x hk' hx).1 (e x) (by rw [he x]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  have hinv : ∀ x, x.length = n → BlockCipher.dec pB bc k (e x) = PMF.pure x := fun x hx =>
    dec_enc pB bc hC k x (e x) hk' hx (he x)
  have hL := hmsg msg hm
  have hch : ∀ m ∈ chunks n (CTR.blocks n msg) msg, m.length = n :=
    length_of_mem_chunks n _ msg (le_of_eq hL)
  have hflat : (chunks n (CTR.blocks n msg) msg).flatten = msg := flatten_chunks n _ msg hL
  unfold Cipher.decryptLaw
  rw [(h k hk).1 msg hm, encLaw, PMF.bind_bind]
  have e1 : ∀ x ∈ (uniformWord n).support,
      ((chainW (BlockCipher.enc pB bc k) x (chunks n (CTR.blocks n msg) msg)).map
        (x ++ ·)).bind (Cipher.dec p impl k) = PMF.pure msg := by
    intro x hx
    have hxl := BitString.length_of_mem_support_uniformList hx
    obtain ⟨h1, h2, h3, h4⟩ := chainE_spec n _ _ e hg hel hinv _ x hch hxl
    have hlen := length_flatten_of n _ h2
    have hc : Cipher.IsMsg p (chainE e x (chunks n (CTR.blocks n msg) msg)).flatten := by
      unfold Cipher.IsMsg HasLen
      rw [hlen, h3, length_chunks, hL]
      exact hm
    rw [h1, PMF.pure_map, PMF.pure_bind, (h k hk).2 x _ hxl hc, decLaw]
    have hb : CTR.blocks n (chainE e x (chunks n (CTR.blocks n msg) msg)).flatten =
        (chainE e x (chunks n (CTR.blocks n msg) msg)).length := by
      rw [CTR.blocks, hlen, h3, length_chunks]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [CTR.blocks, h0]
      · exact Nat.mul_div_cancel _ hpos
    rw [hb, chunks_flatten n _ h2, h4, hflat]
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ e1, PMF.bind_const]
  exact PMF.pure_apply_self msg

/-! ### The reduction and the bound -/

/-- **The law of the block-cipher adversary** `B_b` of `A` (the book's `B` for the fixed bit `b`):
against the block-cipher challenger answering with any deterministic function
`g : {0,1}^n → {0,1}^n`, `B_b` outputs `[true]` with the probability that `A` outputs `[true]`
against the CBC challenger of Experiment `b` built on `g`. (`B_b` relays `A`'s queries
`(m₀, m₁)`: it draws `c[0] ←R {0,1}^n`, queries `m_b[j] ⊕ c[j]` for `j < v` and answers
`c[0] ‖ … ‖ c[v]`.) -/
def ReductionLaw (p : Cipher.Params) (pB : BlockCipher.Params) (A : Machine 1) (b : Bool)
    (B : Machine 1) : Prop :=
  ∀ g, PRFMAC.DetFun pB.blockLen pB.blockLen g →
    (B.runWith (PRF.evalOracle pB.blockLen g) (BlockCipher.paramsWord pB) ()).toOuterMeasure
        {x | x.1 = [true]} =
      (A.runWith (CPACipher.cpaOracle p (encLaw pB.blockLen g) b) (Cipher.paramsWord p)
        ()).toOuterMeasure {x | x.1 = [true]}

/-- `BCadv[B, E]` as a signed difference. -/
noncomputable def bcAdv (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig) (B : Machine 1) : ℝ :=
  outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB bc) B) -
    outputsOne (BlockCipher.bcExp pB (BlockCipher.idealPerm pB) B)

theorem outputsOne_real (p : Cipher.Params) (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig)
    (impl : Impl Cipher.sig) (h : IsCBCImpl p pB bc impl) (hC : BlockCipher.Correct pB bc)
    (hkey : p.keyLen = pB.keyLen) (A : Machine 1) (b : Bool) (B : Machine 1)
    (hB : ReductionLaw p pB A b B) :
    outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) b A) =
      outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB bc) B) := by
  unfold outputsOne prob CPACipher.cpaExp BlockCipher.bcExp BlockCipher.realPerm
  congr 1
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, hkey]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ (uniformWord pB.keyLen).support
  · have hkl := BitString.length_of_mem_support_uniformList hk
    rw [Function.comp_apply, hB _ (detFun_enc pB bc hC k hkl)]
    have e : CPACipher.cpaOracle p (Cipher.enc p impl k) b =
        CPACipher.cpaOracle p (encLaw pB.blockLen (BlockCipher.enc pB bc k)) b := by
      funext q u
      unfold CPACipher.cpaOracle
      rcases hq : CPACipher.lorPair p b q.2 with _ | msg
      · rfl
      · simp only
        rw [(h k (hkl.trans hkey.symm)).1 msg (CTR.isMsg_of_lorPair hq)]
    rw [e]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]

theorem toOuterMeasure_map_unit (Y : PMF (List Bool)) :
    (Y.map fun y => (y, ())).toOuterMeasure {x | x.1 = [true]} = Y [true] := by
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun y : List Bool => (y, ())) ⁻¹' {x : List Bool × Unit | x.1 = [true]} = {[true]} := by
    ext y; simp
  rw [this, PMF.toOuterMeasure_apply_singleton]

theorem outputsOne_ideal (p : Cipher.Params) (pB : BlockCipher.Params)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length)
    (A : Machine 1) (b : Bool) (B : Machine 1) (hB : ReductionLaw p pB A b B) :
    outputsOne (BlockCipher.bcExp pB (BlockCipher.idealPerm pB) B) =
      ((gPerm p pB.blockLen b (A.machine.runOracle A.time (Cipher.paramsWord p))) [true]).toReal := by
  unfold outputsOne prob BlockCipher.bcExp BlockCipher.idealPerm
  congr 1
  rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, gPerm, PMF.bind_apply]
  refine tsum_congr fun σ => ?_
  rw [Function.comp_apply]
  congr 1
  rw [hB (BlockCipher.applyPerm σ) (fun x _ => ⟨_, PRF.funWord_length _, rfl⟩), Machine.runWith,
    show BlockCipher.applyPerm σ = PRF.applyFun (⇑σ) from rfl,
    runWith_cpaOracle_applyFun p pB.blockLen b σ hmsg, toOuterMeasure_map_unit]
  rfl

/-- **The bound of Theorem 5.4** (Boneh–Shoup (5.22) with the two wrappers `B₀, B₁`):
`CPAadv[A, E'] ≤ BCadv[B₀, E] + BCadv[B₁, E] + 2 · (2 C(ℓT, 2) + ℓT · ℓ) / 2^n` with
`T = A.time` (the clock bounds the number of queries). -/
theorem cpaAdv_le (p : Cipher.Params) (pB : BlockCipher.Params) (bc : Impl BlockCipher.sig)
    (impl : Impl Cipher.sig) (h : IsCBCImpl p pB bc impl) (hC : BlockCipher.Correct pB bc)
    (hkey : p.keyLen = pB.keyLen) (ℓ : ℕ)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length)
    (A : Machine 1) (B : Bool → Machine 1) (hB : ∀ b, ReductionLaw p pB A b (B b)) :
    |outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) false A) -
        outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) true A)| ≤
      |bcAdv pB bc (B false)| + |bcAdv pB bc (B true)| +
        2 * (((ℓ * A.time).choose 2 * 2 + ℓ * A.time * ℓ : ℕ) / 2 ^ pB.blockLen : ℝ) := by
  have hQ : (A.machine.runOracle A.time (Cipher.paramsWord p)).IsQueryBounded A.time :=
    (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
  have hc := perm_diff_le p pB.blockLen ℓ hv _ hQ
  rw [← outputsOne_ideal p pB hmsg A false _ (hB false),
    ← outputsOne_ideal p pB hmsg A true _ (hB true)] at hc
  rw [outputsOne_real p pB bc impl h hC hkey A false _ (hB false),
    outputsOne_real p pB bc impl h hC hkey A true _ (hB true)]
  unfold bcAdv
  rw [abs_le] at hc ⊢
  have a0 := abs_le.mp (le_refl |outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB bc)
    (B false)) - outputsOne (BlockCipher.bcExp pB (BlockCipher.idealPerm pB) (B false))|)
  have a1 := abs_le.mp (le_refl |outputsOne (BlockCipher.bcExp pB (BlockCipher.realPerm pB bc)
    (B true)) - outputsOne (BlockCipher.bcExp pB (BlockCipher.idealPerm pB) (B true))|)
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, hc.1, hc.2]

/-! ### Bits -/

/-- The last term of (5.22) is at most `4 T²ℓ² / 2^n`. -/
theorem term_le (ℓ T : ℕ) :
    (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) : ℝ) ≤ 2 * ((T : ℝ) ^ 2 * (ℓ : ℝ) ^ 2) := by
  have h1 : (ℓ * T).choose 2 * 2 ≤ (ℓ * T) * (ℓ * T) := by
    have := CTR.two_mul_choose_two_le (ℓ * T); omega
  have h2 : ℓ * T * ℓ ≤ (ℓ * T) * (ℓ * T) := by
    rcases Nat.eq_zero_or_pos T with h0 | hpos
    · simp [h0]
    · calc ℓ * T * ℓ = ℓ * T * ℓ * 1 := (mul_one _).symm
        _ ≤ ℓ * T * ℓ * T := Nat.mul_le_mul_left _ hpos
        _ = (ℓ * T) * (ℓ * T) := by ring
  have h3 : (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) : ℝ) ≤ ((2 * ((ℓ * T) * (ℓ * T)) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (ℓ * T).choose 2 * 2 + ℓ * T * ℓ ≤ 2 * ((ℓ * T) * (ℓ * T)))
  refine h3.trans (le_of_eq ?_)
  push_cast; ring

/-- **Theorem 5.4, given the reduction.** If `E` is a correct block cipher secure with `λ'` bits
and every CPA adversary `A` has block-cipher adversaries `B₀, B₁` with the reduction law and
`cost B_b ≤ R · cost A`, then the CBC cipher is CPA secure with `λ` bits as soon as
`2^(λ + 4) · R ≤ 2^λ'` and `2^(4λ + 17) · ℓ⁴ ≤ 2^(2n)`. -/
theorem cpaSecure_of_reduction (p : Cipher.Params) (pB : BlockCipher.Params)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig) (h : IsCBCImpl p pB bc impl)
    (hC : BlockCipher.Correct pB bc) (hSec : BlockCipher.Secure pB bc)
    (hkey : p.keyLen = pB.keyLen) (ℓ : ℕ)
    (hv : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg ≤ ℓ)
    (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks pB.blockLen msg * pB.blockLen = msg.length)
    (R : ℕ) (hR : 2 ^ (p.secBits + 4) * R ≤ 2 ^ pB.secBits)
    (hn : 2 ^ (4 * p.secBits + 17) * ℓ ^ 4 ≤ 2 ^ (2 * pB.blockLen))
    (hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, ReductionLaw p pB A b (B b)) ∧ ∀ b, (B b).cost ≤ R * A.cost) :
    CPACipher.CPASecure p impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hadv := cpaAdv_le p pB bc impl h hC hkey ℓ hv hmsg A B hB
  set d := outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) false A) -
    outputsOne (CPACipher.cpaExp p (Cipher.enc p impl) true A) with hd
  set a₀ := bcAdv pB bc (B false)
  set a₁ := bcAdv pB bc (B true)
  set s := 2 * (((ℓ * A.time).choose 2 * 2 + ℓ * A.time * ℓ : ℕ) / 2 ^ pB.blockLen : ℝ)
  set c : ℝ := (A.cost : ℝ) with hcdef
  set Λ : ℝ := (2 : ℝ) ^ p.secBits with hΛ
  set Nn : ℝ := (2 : ℝ) ^ pB.blockLen with hNn
  set L : ℝ := (ℓ : ℝ)
  have hΛpos : 0 < Λ := by positivity
  have hNpos : 0 < Nn := by positivity
  have hc1 : (1 : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Machine.one_le_cost A
  have hd1 : |d| ≤ 1 := by
    have h0 := CTR.outputsOne_mem (CPACipher.cpaExp p (Cipher.enc p impl) false A)
    have h1 := CTR.outputsOne_mem (CPACipher.cpaExp p (Cipher.enc p impl) true A)
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  unfold IndistBits
  rw [← hd, ← hΛ, ← hcdef]
  by_cases hbig : 9 * Λ ≤ c
  · have : d ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg d) hd1
    nlinarith
  push Not at hbig
  -- the block-cipher terms: `9 · 2^λ · a_b² ≤ c`
  have hRpos : (0 : ℝ) < R := by
    have h1 : 1 ≤ (B false).cost := Machine.one_le_cost _
    have : 0 < R * A.cost := lt_of_lt_of_le h1 (hc false)
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hR' : 16 * Λ * R ≤ (2 : ℝ) ^ pB.secBits := by
    have := (Nat.cast_le (α := ℝ)).mpr hR
    push_cast at this
    rw [pow_add] at this
    rw [hΛ]; linarith
  have hab : ∀ b, 9 * Λ * (bcAdv pB bc (B b)) ^ 2 ≤ c := by
    intro b
    have h1 := hSec (B b)
    unfold IndistBits at h1
    have h2 : (2 : ℝ) ^ pB.secBits * (bcAdv pB bc (B b)) ^ 2 ≤ R * c := by
      refine h1.trans ?_
      rw [hcdef]; exact_mod_cast hc b
    have h3 : 16 * Λ * (bcAdv pB bc (B b)) ^ 2 * R ≤ c * R := by
      have := mul_le_mul_of_nonneg_right hR' (sq_nonneg (bcAdv pB bc (B b)))
      nlinarith
    have h4 := le_of_mul_le_mul_right h3 hRpos
    nlinarith [sq_nonneg (bcAdv pB bc (B b))]
  -- the collision term: `9 · 2^λ · s² ≤ c`
  have hT : (A.time : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast PRPSwitch.time_le_cost A
  have hs0 : 0 ≤ s := by positivity
  have hs : s ≤ 4 * c ^ 2 * L ^ 2 / Nn := by
    have h1 := term_le ℓ A.time
    have hT0 : (0 : ℝ) ≤ A.time := Nat.cast_nonneg _
    have h2 : ((A.time : ℝ) ^ 2 * L ^ 2) ≤ c ^ 2 * L ^ 2 := by
      have := pow_le_pow_left₀ hT0 hT 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg L)
    show 2 * ((((ℓ * A.time).choose 2 * 2 + ℓ * A.time * ℓ : ℕ) : ℝ) / Nn) ≤ 4 * c ^ 2 * L ^ 2 / Nn
    rw [show 4 * c ^ 2 * L ^ 2 / Nn = 2 * ((2 * (c ^ 2 * L ^ 2)) / Nn) by ring]
    gcongr
    linarith
  have hn' : 131072 * Λ ^ 4 * L ^ 4 ≤ Nn ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this
    rw [hΛ, hNn, ← pow_mul, ← pow_mul]
    rw [pow_add, show 4 * p.secBits = p.secBits * 4 by ring,
      show 2 * pB.blockLen = pB.blockLen * 2 by ring] at this
    norm_num at this ⊢
    linarith
  have hc3 : c ^ 3 ≤ 729 * Λ ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) hbig.le 3
    nlinarith
  have hkey3 : 144 * Λ * c ^ 3 * L ^ 4 ≤ Nn ^ 2 := by
    have hL4 : 0 ≤ L ^ 4 := by positivity
    have : 144 * Λ * c ^ 3 * L ^ 4 ≤ 144 * Λ * (729 * Λ ^ 3) * L ^ 4 := by gcongr
    nlinarith [pow_pos hΛpos 4]
  have hss : 9 * Λ * s ^ 2 ≤ c := by
    have h2 : 9 * Λ * (4 * c ^ 2 * L ^ 2 / Nn) ^ 2 = c * (144 * Λ * c ^ 3 * L ^ 4) / Nn ^ 2 := by
      field_simp; ring
    have h3 : c * (144 * Λ * c ^ 3 * L ^ 4) / Nn ^ 2 ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 9 * Λ * s ^ 2 ≤ 9 * Λ * (4 * c ^ 2 * L ^ 2 / Nn) ^ 2 := by gcongr
      _ ≤ c := h2 ▸ h3
  have hsq : d ^ 2 ≤ 3 * (a₀ ^ 2 + a₁ ^ 2 + s ^ 2) := by
    have h1 : d ^ 2 ≤ (|a₀| + |a₁| + s) ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hadv 2
    nlinarith [sq_abs a₀, sq_abs a₁, sq_nonneg (|a₀| - |a₁|), sq_nonneg (|a₀| - s),
      sq_nonneg (|a₁| - s)]
  have h0 := hab false
  have h1 := hab true
  nlinarith

/-! ### At the parameters of Theorem 5.4 -/

/-- **(5.22) at the parameters `params λ κ n ℓ`, `bcParams λ' κ n`.** -/
theorem cpaAdv_le_params (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig)
    (h : IsCBCImpl (params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc)
    (A : Machine 1) (B : Bool → Machine 1)
    (hB : ∀ b, ReductionLaw (params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) :
    |outputsOne (CPACipher.cpaExp (params secBits keyLen blockLen maxBlocks)
        (Cipher.enc (params secBits keyLen blockLen maxBlocks) impl) false A) -
      outputsOne (CPACipher.cpaExp (params secBits keyLen blockLen maxBlocks)
        (Cipher.enc (params secBits keyLen blockLen maxBlocks) impl) true A)| ≤
      |bcAdv (PRPSwitch.bcParams secBits' keyLen blockLen) bc (B false)| +
        |bcAdv (PRPSwitch.bcParams secBits' keyLen blockLen) bc (B true)| +
        2 * (((maxBlocks * A.time).choose 2 * 2 + maxBlocks * A.time * maxBlocks : ℕ) /
          2 ^ blockLen : ℝ) :=
  cpaAdv_le _ _ bc impl h hC rfl maxBlocks (fun _ hm => (blocks_of_isMsg hm).1)
    (fun _ hm => (blocks_of_isMsg hm).2) A B hB

/-- **Theorem 5.4 at the parameters of the book, given the reduction.** -/
theorem secure_params (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig)
    (h : IsCBCImpl (params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc)
    (hSec : BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc) (R : ℕ)
    (hR : 2 ^ (secBits + 4) * R ≤ 2 ^ secBits')
    (hn : 2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen))
    (hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, ReductionLaw (params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) ∧
      ∀ b, (B b).cost ≤ R * A.cost) :
    CPACipher.CPASecure (params secBits keyLen blockLen maxBlocks) impl :=
  cpaSecure_of_reduction _ _ bc impl h hC hSec rfl maxBlocks
    (fun _ hm => (blocks_of_isMsg hm).1) (fun _ hm => (blocks_of_isMsg hm).2) R hR hn hred

/-- Correctness at the parameters of Theorem 5.4. -/
theorem correct_params (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig) (impl : Impl Cipher.sig)
    (h : IsCBCImpl (params secBits keyLen blockLen maxBlocks)
      (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc) :
    Cipher.Correct (params secBits keyLen blockLen maxBlocks) impl :=
  correct_of_isCBCImpl _ _ bc impl h hC rfl (fun _ hm => (blocks_of_isMsg hm).2)

/-! ### Sanity -/

/-- The message space contains the messages of `j ≤ ℓ` blocks, so the game is not vacuous. -/
theorem isMsg_params_replicate (secBits keyLen blockLen maxBlocks j : ℕ) (hj : j ≤ maxBlocks) :
    Cipher.IsMsg (params secBits keyLen blockLen maxBlocks) (List.replicate (j * blockLen) false) :=
  CTR.isMsg_params.mpr ⟨j, hj, List.length_replicate⟩

/-- The collision term is at most `2 (T²ℓ² + Tℓ²) / N`, close to the book's `2Q²ℓ²/N`. -/
theorem term_le_book (ℓ T n : ℕ) :
    2 * (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) / 2 ^ n : ℝ) ≤
      2 * ((T : ℝ) ^ 2 * ℓ ^ 2 + T * ℓ ^ 2) / 2 ^ n := by
  have h1 : (ℓ * T).choose 2 * 2 ≤ (ℓ * T) * (ℓ * T) := by
    have := CTR.two_mul_choose_two_le (ℓ * T); omega
  have h2 : ((((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ)) : ℝ) ≤ (T : ℝ) ^ 2 * ℓ ^ 2 + T * ℓ ^ 2 := by
    have : (((ℓ * T).choose 2 * 2 + ℓ * T * ℓ : ℕ) : ℝ) ≤ (((ℓ * T) * (ℓ * T) + ℓ * T * ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right h1 _
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  rw [mul_div_assoc]
  gcongr

end Foundations.CBC
