import Definitions.Def_Foundations_Lamport_Machines

/-!
# Lamport's one-time signature: correctness and security under the corrected laws

Boneh–Shoup, *A Graduate Course in Applied Cryptography* (v0.6), Section 14.1, **Theorem 14.1**
(p. 584): if `f` is one-way, Lamport's scheme is a secure one-time signature. This file restates
the law-level results of `Def_Foundations_Impl_Lamport` for the **corrected laws**
`IsLamportN` (`Def_Foundations_Lamport_Machines`), and adds a variant of the reduction law that an
explicit machine with a fixed post-processor can meet.

## Why a restatement

`Def_Foundations_Impl_Lamport` proves correctness (`correct_of_isLamport`), the real-game bound
(`forge_le`) and the security theorem (`oneTimeSecure_of_reduction`) for every implementation
with the laws `IsLamport`. These laws are **unsatisfiable** for `v ≥ 1` (their `V` law covers
public keys with entries of any length, which a clocked machine cannot read past; see
`Def_Foundations_Lamport_Machines`). The proofs only use `V` at the honest public keys
`⟨xs.map f⟩` with `xs` in the support of `G`, which is exactly what `IsLamportN` states. Here:

* `correct_of_isLamportN`, `forge_leN`: as `correct_of_isLamport`, `forge_le`, from `IsLamportN`;
* `forge_le_iowN`, `oneTimeSecure_of_reductionN`: Theorem 14.1 with the reduction law
  `ReductionLaw` of `Def_Foundations_Impl_Lamport`, from `IsLamportN`.

## A reduction law with a canonical post-processing (`ReductionLawN`)

`ReductionLaw` asks `B` to output `post p j o`, the entry `⌊j/2⌋` of the signature of the forgery
`o = ⟨m, ⟨σ₀, …⟩⟩`, **whatever the lengths** of `m` and of the entries. A machine computing it must
parse a word as long as `A`'s output with a description independent of `A`. A good forgery is
always in the canonical form `⟨m, ⟨σ₀, …, σ_{v−1}⟩⟩` with `|m| = v` and `|σᵢ| = n` (`Canon`, a
fixed length `canonLen p`: `canon_length`), and only good forgeries count in the proof. So:

* `postN p j o = post p j o` if `Canon p o`, and `[]` otherwise (`postN_of_goodR`: they agree on
  good runs); a fixed machine reading at most `canonLen p + 1` bits of `o` computes it;
* `redJP P`, `ReductionLawP P`: the reduction law with any post-processing `P j o`
  (`redJP (fun j => post p j) = redJ`, `reductionLawP_post`);
  `ReductionLawN = ReductionLawP (postN p)`;
* `forge_le_iowP`, `oneTimeSecure_of_reductionP`: Theorem 14.1 for every `P` agreeing with `post`
  on good runs; `oneTimeSecure_of_reductionLawN` for `postN`.

The bound is unchanged: `SIGadv[A] ≤ c · OWadv[B]`, so `λ = k − log₂(c · F)` bits when every `A`
has a `B` with the reduction law and `cost B ≤ F · cost A`.
-/

namespace Foundations.Lamport

open SigabaNeo Cslib
open scoped ENNReal

/-! ### Correctness and the real game under `IsLamportN` -/

/-- **Correctness** of every implementation with the corrected Lamport laws. -/
theorem correct_of_isLamportN (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hL : IsLamportN p f impl) : Signature.Correct (sigParams p) impl := by
  intro keys hkeys m hm
  rw [hL.1, PMF.support_map] at hkeys
  obtain ⟨xs, hxs, rfl⟩ := hkeys
  obtain ⟨hlen, hwords⟩ := mem_support_uniformWords hxs
  have hm' : m.length = p.msgLen := isMsg_sigParams.1 hm
  unfold Signature.verifyLaw
  rw [hL.2.1 xs hlen hwords m hm', PMF.pure_bind, hL.2.2 xs hlen hwords m _ hm']
  have hacc : Accepts p.len f (xs.map f) m (encodeTuple (selectKeys xs m)) := by
    refine ⟨selectKeys xs m, ?_, ?_⟩
    · have := decodeArgs_encodeTuple (selectKeys xs m)
      simpa [selectKeys] using this
    · intro i hi
      have hp : pos i (m.getD i false) < xs.length := hlen ▸ pos_lt _ (hm' ▸ hi)
      rw [selectKeys_spec xs hi, getD_map_of_lt f hp]
      refine ⟨hwords _ ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
  simp [verifyOut, hacc]

/-- **The real game** under the corrected laws: `SIGadv[A]` is at most the probability that `A`
wins against uniform keys and the real one-time signing oracle. -/
theorem forge_leN (p : Params) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hL : IsLamportN p f impl) (A : Machine 1) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
        (realRun p f xs A).toOuterMeasure {r | WinR p f xs r} := by
  unfold Signature.forgeExp
  rw [hL.1, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun xs => ?_
  by_cases hxs : xs ∈ (uniformWords p.len (2 * p.msgLen)).support
  · obtain ⟨hlen, hwords⟩ := mem_support_uniformWords hxs
    have hO : Signature.signOracle (sigParams p) impl (some 1) (encodeTuple xs) =
        oracleWith p (realAns xs) := by
      funext q log
      unfold Signature.signOracle oracleWith
      split_ifs with hc
      · rw [hL.2.1 xs hlen hwords q.2 (isMsg_sigParams.1 hc.1), PMF.pure_map]
        rfl
      · rfl
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [Function.comp_apply]
    rw [hO]
    refine toOuterMeasure_bind_le _ _ _ _ fun r _ o ho hw => ?_
    split at ho
    · rename_i m σ hd
      rw [PMF.support_map] at ho
      obtain ⟨w, hw', rfl⟩ := ho
      simp only [Signature.Wins] at hw
      obtain ⟨hm, hwt, hnot⟩ := hw
      have hm' := isMsg_sigParams.1 hm
      rw [hL.2.2 xs hlen hwords m σ hm', PMF.support_pure, Set.mem_singleton_iff] at hw'
      subst hw'
      refine ⟨m, σ, hd, hm', ?_, hnot⟩
      by_contra hna
      simp [verifyOut, hna] at hwt
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
      subst ho
      simp [Signature.Wins] at hw
  · rw [(PMF.apply_eq_zero_iff _ xs).2 hxs, zero_mul, zero_mul]

/-! ### The reduction law with a post-processing -/

/-- `B`'s run for the position `j` with the post-processing `P j` of `A`'s output (`redJ` is the
case `P j = post p j`). -/
noncomputable def redJP (P : ℕ → List Bool → List Bool) (p : Params) (f : List Bool → List Bool)
    (A : Machine 1) (j : ℕ) : PMF (List Bool × Option (List Bool)) :=
  (uniformWords p.len (2 * p.msgLen)).bind fun xs => (uniformWord p.len).bind fun x =>
    (simRun p f j xs (f x) A).map fun r => (P j r.1, some (f x))

/-- **The reduction law with the post-processing `P`**: against the challenger of Attack Game
14.1, the joint law of `B`'s output and the challenger's final state is `j ← ρ`, then
`redJP P p f A j`. -/
def ReductionLawP (P : ℕ → List Bool → List Bool) (p : Params) (q : IterOneWay.Params)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (ρ : PMF ℕ) (A B : Machine 1) : Prop :=
  B.runWith (IterOneWay.iowOracle q g) (IterOneWay.paramsWord q) none = ρ.bind (redJP P p f A)

theorem redJP_post (p : Params) (f : List Bool → List Bool) (A : Machine 1) (j : ℕ) :
    redJP (fun j => post p j) p f A j = redJ p f A j := rfl

theorem reductionLawP_post (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (ρ : PMF ℕ) (A B : Machine 1) :
    ReductionLawP (fun j => post p j) p q g f ρ A B ↔ ReductionLaw p q g f ρ A B := Iff.rfl

/-- `B`'s run for a position `j < 2v` with any post-processing, after resampling the unused
entry `j`: the simulation on uniform keys `zs` with `y = f(zs_j)`. -/
theorem redJP_eq (P : ℕ → List Bool → List Bool) (p : Params) (f : List Bool → List Bool)
    (A : Machine 1) (j : ℕ) (hj : j < 2 * p.msgLen) :
    redJP P p f A j = (uniformWords p.len (2 * p.msgLen)).bind fun zs =>
      (simRun p f j zs (f (zs.getD j [])) A).map fun r => (P j r.1, some (f (zs.getD j []))) := by
  conv_rhs => rw [← uniformWords_resample p.len _ j hj]
  rw [PMF.bind_bind]
  unfold redJP
  refine Probability.PMF.bind_congr_on_support _ _ _ fun xs hxs => ?_
  obtain ⟨hlen, -⟩ := mem_support_uniformWords hxs
  rw [PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  have hjl : j < xs.length := hlen ▸ hj
  have hget : (xs.set j x).getD j [] = x := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjl)]
    simp
  rw [hget]
  unfold simRun
  rw [simAns_set, List.map_set, List.set_set]

/-- `B`'s output with the post-processing `P` is an `n`-bit preimage of `y`. -/
def OWWinP (P : ℕ → List Bool → List Bool) (p : Params) (f : List Bool → List Bool)
    (y : List Bool) (j : ℕ) (r : List Bool × Log) : Prop :=
  (P j r.1).length = p.len ∧ f (P j r.1) = y

theorem redJP_owOk (P : ℕ → List Bool → List Bool) (p : Params) (f : List Bool → List Bool)
    (A : Machine 1) (j : ℕ) (hj : j < 2 * p.msgLen) :
    (redJP P p f A j).toOuterMeasure {z | OwOk p f z} =
      ∑' zs, uniformWords p.len (2 * p.msgLen) zs *
        (simRun p f j zs (f (zs.getD j [])) A).toOuterMeasure
          {r | OWWinP P p f (f (zs.getD j [])) j r} := by
  rw [redJP_eq P p f A j hj, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun zs => ?_
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext r
  simp only [Set.mem_preimage, Set.mem_setOf_eq, OwOk, OWWinP, Option.some.injEq]
  constructor
  · rintro ⟨y, rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩

/-- **`B`'s success** with the post-processing `P`: `Σ_{j < 2v} ρ(j) · Pr[B wins | j] ≤ OWadv[B]`. -/
theorem sum_le_iowP (P : ℕ → List Bool → List Bool) (p : Params) (k : ℕ)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (ρ : PMF ℕ) (A B : Machine 1)
    (hB : ReductionLawP P p (owParams k p.len) g f ρ A B) :
    ∑ j ∈ Finset.range (2 * p.msgLen), ρ j * (redJP P p f A j).toOuterMeasure {z | OwOk p f z} ≤
      (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} := by
  unfold IterOneWay.iowExp
  rw [hB, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_toOuterMeasure_bind _ _ _ (OwOk p f) ?_) zero_le) (sum_le_tsum _)
  rintro ⟨w, oy⟩ _ ⟨y, hy, hw, hfy⟩ b hb
  simp only at hy hw hfy
  subst hy
  simp only at hb
  rw [if_pos (show w.length = (owParams k p.len).len from hw), hf w hw, PMF.pure_map,
    PMF.support_pure, Set.mem_singleton_iff] at hb
  simp [hb, hfy]

/-- **Theorem 14.1, the probability bound**, for the corrected laws and any post-processing `P`
that agrees with `post` on good runs: `SIGadv[A] ≤ c · OWadv[B]`. -/
theorem forge_le_iowP (P : ℕ → List Bool → List Bool) (p : Params) (k : ℕ)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hv : 1 ≤ p.msgLen) (hf : Computes (owParams k p.len) g f) (hL : IsLamportN p f impl)
    (hP : ∀ xs : List (List Bool), xs.length = 2 * p.msgLen → ∀ j r, GoodR p f xs j r →
      P j r.1 = post p j r.1)
    (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (A B : Machine 1)
    (hB : ReductionLawP P p (owParams k p.len) g f ρ A B) :
    (Signature.forgeExp (sigParams p) impl (some 1) A).toOuterMeasure
        {o | Signature.Wins (sigParams p) o} ≤
      ENNReal.ofReal c *
        (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} := by
  calc _ ≤ ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          (realRun p f xs A).toOuterMeasure {r | WinR p f xs r} := forge_leN p f impl hL A
    _ ≤ ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          ∑ j ∈ Finset.range (2 * p.msgLen),
            (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} :=
        tsum_le_tsum fun xs => mul_le_mul_of_nonneg_left (real_win_le p f xs hv A) zero_le
    _ = ∑ j ∈ Finset.range (2 * p.msgLen), ∑' xs, uniformWords p.len (2 * p.msgLen) xs *
          (realRun p f xs A).toOuterMeasure {r | GoodR p f xs j r} := by
        simp_rw [Finset.mul_sum]
        exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ ≤ ∑ j ∈ Finset.range (2 * p.msgLen),
          (redJP P p f A j).toOuterMeasure {z | OwOk p f z} := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [redJP_owOk P p f A j hj']
        refine tsum_le_tsum fun xs => ?_
        by_cases hxs : xs ∈ (uniformWords p.len (2 * p.msgLen)).support
        · obtain ⟨hlen, -⟩ := mem_support_uniformWords hxs
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [real_good_eq_sim p f xs j (hlen ▸ hj') A]
          refine PMF.toOuterMeasure_mono _ fun r hr => ?_
          have hw := good_imp_owWin p f xs hlen j r hr.1
          show OWWinP P p f (f (xs.getD j [])) j r
          unfold OWWinP
          rw [hP xs hlen j r hr.1]
          exact hw
        · rw [(PMF.apply_eq_zero_iff _ _).2 hxs, zero_mul, zero_mul]
    _ ≤ ∑ j ∈ Finset.range (2 * p.msgLen),
          ENNReal.ofReal c * (ρ j * (redJP P p f A j).toOuterMeasure {z | OwOk p f z}) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_assoc]
        exact le_mul_of_one_le_left zero_le
          (one_le_ofReal_mul hc (PMF.apply_ne_top _ _) (hρ j (Finset.mem_range.1 hj)))
    _ = ENNReal.ofReal c * ∑ j ∈ Finset.range (2 * p.msgLen),
          ρ j * (redJP P p f A j).toOuterMeasure {z | OwOk p f z} := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_iowP P p k g f hf ρ A B hB) zero_le

/-- **Theorem 14.1 under the corrected laws, given the reduction with the post-processing `P`.**
If `g` computes `f` and is one-way with `k` bits, the position law `ρ` gives each of the `2v`
positions probability at least `1/c`, `P` agrees with `post` on good runs, and every adversary
`A` has a reduction `B` with the reduction law `ReductionLawP P` and `cost B ≤ F · cost A`, then
every implementation with the laws `IsLamportN` is a secure one-time signature with `λ` bits
whenever `2^λ · c · F ≤ 2^k`. -/
theorem oneTimeSecure_of_reductionP (P : ℕ → List Bool → List Bool) (p : Params) (k : ℕ)
    (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (impl : Impl Signature.sig)
    (hv : 1 ≤ p.msgLen) (hf : Computes (owParams k p.len) g f) (hL : IsLamportN p f impl)
    (hP : ∀ xs : List (List Bool), xs.length = 2 * p.msgLen → ∀ j r, GoodR p f xs j r →
      P j r.1 = post p j r.1)
    (how : IterOneWay.OneWayOnIterates (owParams k p.len) g) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (F : ℕ)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLawP P p (owParams k p.len) g f ρ A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (c * F) ≤ 2 ^ k) :
    Signature.QTimeSecure 1 (sigParams p) impl := by
  intro A
  obtain ⟨B, hB, hcost⟩ := hred A
  have key := forge_le_iowP P p k g f impl hv hf hL hP ρ c hc hρ A B hB
  have hne : (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
  have hadv : prob (Signature.forgeExp (sigParams p) impl (some 1) A)
      (Signature.Wins (sigParams p)) ≤
      c * prob (IterOneWay.iowExp (owParams k p.len) g B) (fun w => w = true) + 0 := by
    rw [add_zero]
    unfold prob
    calc _ ≤ (ENNReal.ofReal c *
          (IterOneWay.iowExp (owParams k p.len) g B).toOuterMeasure {w | w = true}).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) key
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact NumberKit.winBits_of_reduction hc le_rfl (Machine.one_le_cost A) hadv hcost (how B)
    (by rw [mul_zero, add_zero]; exact hpar)

/-- **Theorem 14.1 under the corrected laws, with the original reduction law** `ReductionLaw`
(`B` outputs `post p j` of `A`'s output). -/
theorem oneTimeSecure_of_reductionN (p : Params) (k : ℕ) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (impl : Impl Signature.sig) (hv : 1 ≤ p.msgLen)
    (hf : Computes (owParams k p.len) g f) (hL : IsLamportN p f impl)
    (how : IterOneWay.OneWayOnIterates (owParams k p.len) g) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (F : ℕ)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw p (owParams k p.len) g f ρ A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (c * F) ≤ 2 ^ k) :
    Signature.QTimeSecure 1 (sigParams p) impl :=
  oneTimeSecure_of_reductionP (fun j => post p j) p k g f impl hv hf hL
    (fun _ _ _ _ _ => rfl) how ρ c hc hρ F hred hpar

/-! ### The canonical post-processing -/

/-- `A`'s output is in the canonical form `⟨m, ⟨σ₀, …, σ_{v−1}⟩⟩` with `|m| = v` and `|σᵢ| = n`. -/
def Canon (p : Params) (o : List Bool) : Prop :=
  ∃ m : List Bool, ∃ ss : List (List Bool), o = encodeTuple [m, encodeTuple ss] ∧
    m.length = p.msgLen ∧ ss.length = p.msgLen ∧ ∀ s ∈ ss, s.length = p.len

/-- The length of the canonical words. -/
def canonLen (p : Params) : ℕ :=
  2 * p.msgLen + 1 + (2 * (p.msgLen * (2 * p.len + 1)) + 1)

open Classical in
/-- **The canonical post-processing**: `post p j o` on canonical words, `[]` otherwise. -/
noncomputable def postN (p : Params) (j : ℕ) (o : List Bool) : List Bool :=
  if Canon p o then post p j o else []

theorem canon_length {p : Params} {o : List Bool} (h : Canon p o) : o.length = canonLen p := by
  obtain ⟨m, ss, rfl, hm, hss, hw⟩ := h
  have h2 := Glue.length_encodeTuple_eq ss p.len hw
  rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame,
    Tape.Prog.encodeTuple_single, Tape.Prog.length_frame, h2, hm, hss, canonLen]

/-- **A good run's output is canonical.** -/
theorem canon_of_goodR (p : Params) (f : List Bool → List Bool) (xs : List (List Bool)) (j : ℕ)
    (r : List Bool × Log) (h : GoodR p f xs j r) : Canon p r.1 := by
  obtain ⟨m, σ, hd, hm, ⟨ss, hss, hall⟩, -, -⟩ := h
  have hsl := decodeArgs_length hss
  refine ⟨m, ss, ?_, hm, hsl.trans hm, fun s hs => ?_⟩
  · rw [← decodeArgs_spec hd, ← decodeArgs_spec hss]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have := (hall i (hsl ▸ hi)).1
    rwa [List.getD_eq_getElem _ _ hi] at this

/-- `postN` agrees with `post` on good runs. -/
theorem postN_of_goodR (p : Params) (f : List Bool → List Bool) (xs : List (List Bool)) (j : ℕ)
    (r : List Bool × Log) (h : GoodR p f xs j r) : postN p j r.1 = post p j r.1 := by
  unfold postN
  rw [if_pos (canon_of_goodR p f xs j r h)]

/-- **The reduction law with the canonical post-processing.** -/
def ReductionLawN (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (ρ : PMF ℕ) (A B : Machine 1) : Prop :=
  ReductionLawP (postN p) p q g f ρ A B

/-- **Theorem 14.1 under the corrected laws, with the canonical reduction law.** -/
theorem oneTimeSecure_of_reductionLawN (p : Params) (k : ℕ) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (impl : Impl Signature.sig) (hv : 1 ≤ p.msgLen)
    (hf : Computes (owParams k p.len) g f) (hL : IsLamportN p f impl)
    (how : IterOneWay.OneWayOnIterates (owParams k p.len) g) (ρ : PMF ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hρ : ∀ j < 2 * p.msgLen, 1 ≤ c * (ρ j).toReal) (F : ℕ)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLawN p (owParams k p.len) g f ρ A B ∧ B.cost ≤ F * A.cost)
    (hpar : (2 : ℝ) ^ p.secBits * (c * F) ≤ 2 ^ k) :
    Signature.QTimeSecure 1 (sigParams p) impl :=
  oneTimeSecure_of_reductionP (postN p) p k g f impl hv hf hL
    (fun xs _ j r h => postN_of_goodR p f xs j r h) how ρ c hc hρ F hred hpar

/-! ### From well-definedness to the length condition -/

/-- A well-defined `g` (`IterOneWay.WellDefined`, the primitive's proposition `0`) that computes
`f` maps `{0,1}^n` into `{0,1}^n`. -/
theorem length_of_wellDefined {k n : ℕ} {g : Impl IterOneWay.sig} {f : List Bool → List Bool}
    (hf : Computes (owParams k n) g f) (hw : IterOneWay.WellDefined (owParams k n) g)
    (x : List Bool) (hx : x.length = n) : (f x).length = n := by
  have h := hw x hx
  rw [hf x hx] at h
  by_contra hne
  unfold prob at h
  have h0 : (PMF.pure (f x)).toOuterMeasure {y : List Bool | y.length = (owParams k n).len} = 0 := by
    rw [PMF.toOuterMeasure_pure_apply, if_neg (by simpa [owParams] using hne)]
  rw [h0] at h
  simp at h

/-! ### Sanity checks -/

/-- The empty word is never canonical when `v ≥ 1`. -/
example (p : Params) : ¬ Canon p [] := by
  rintro ⟨m, ss, h, -⟩
  have := congrArg List.length h
  rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame] at this
  simp only [List.length_nil] at this
  omega

end Foundations.Lamport
