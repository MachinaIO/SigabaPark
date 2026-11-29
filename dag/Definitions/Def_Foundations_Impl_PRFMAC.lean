import Definitions.Def_Foundations_PRF
import Definitions.Def_Foundations_MAC
import CslibFrontier.Probability.PMF.Bind

/-!
# The MAC of a PRF: Theorem 6.2

Boneh–Shoup (v0.6), Section 6.3 (p. 223–224): for a PRF `F` defined over `(K, X, Y)`, the
deterministic MAC system `I_F = (S, V)` over `(K, X, Y)` is

  `S(k, m) := F(k, m)`, `V(k, m, t) := accept iff F(k, m) = t`.

Theorem 6.2 (p. 224): if `F` is a secure PRF and `|Y|` is super-poly, `I_F` is a secure MAC; for
every MAC adversary `A` there is a PRF adversary `B`, an elementary wrapper around `A`, with

  `MACadv[A, I_F] ≤ PRFadv[B, F] + 1/|Y|`.

This file proves the theorem for the primitives `Foundations.PRF` (`Def_Foundations_PRF`) and
`Foundations.MAC` (`Def_Foundations_MAC`), for **any** MAC implementation whose algorithms have the
laws of `I_F` (`IsPRFMacImpl`) and **any** PRF adversary with the law of the book's `B`
(`ReductionLaw`); the explicit machines are not built here (see "Open parts").

**Parameters.** `params λ κ n = {secBits := λ, keyLen := κ, msgLens := {n}}` (messages are the
inputs `X = {0,1}^n`), `prfParams λ' κ n m` for the PRF (`Y = {0,1}^m`, so `1/|Y| = 2^{-m}`).
The generic theorems take any `pM`, `pF` with `pM.keyLen = pF.keyLen` and
`IsMsg pM x ↔ |x| = pF.inLen`.

**Main results.**

* `fresh_guess`: **guessing a random function at an untouched point.** A generic lemma about oracle
  programs: if oracles `O f`, indexed by `f : D → R`, have "touched" points that stay touched, and
  their outcomes that keep `d` untouched do not depend on `f(d)`, then for `f ←R Funs[D, R]` the
  probability that the program's guess `(d, z)` has `d` untouched and `z = f(d)` is at most `1/|R|`.
  Its proof resamples `f(d)` (`sum_update`: `(f, z) ↦ (f[d ↦ z], f(d))` is a bijection) after
  `runWith_agree` (runs of two oracles that agree on good outcomes agree on good final outcomes).
* `forgeExp_eq_real` (**Game 0**): Attack Game 6.1 against an implementation with the laws of
  `I_F` is the game against the MAC of `f = F(k, ·)`, `k ←R K` (`gameWith`).
* `ideal_le`, `prob_ideal_le` (**Game 1**): against `f ←R Funs[X, Y]`, every adversary wins with
  probability at most `2^{-m}`. A winning forgery `(m, t)` is not a signed pair, and every signed
  pair is `(m_i, f(m_i))` (`signedInv_run`), so `m` was not queried (`winsWith_le`) and `t` is a
  guess of `f` at an untouched point.
* `outputsOne_prfExp`: a PRF adversary with the reduction law outputs `1` in Experiment `b` of
  Attack Game 4.2 with the probability that `A` wins Game `b`.
* `macAdv_le`: **the bound of Theorem 6.2**, `MACadv[A, I_F] ≤ PRFadv[B, F] + 2^{-m}`.
* `secure_of_reduction`: **the security bound.** If `F` is well formed, deterministic and secure
  with `λ'` bits, and every adversary `A` has a PRF adversary `B` with the reduction law and
  `cost B ≤ C · cost A`, then `I_F` is secure with `λ` bits as soon as
  `2^(2λ + 2) · C ≤ 2^λ'` and `λ + 1 ≤ m`. (`2^λ' · PRFadv² ≤ cost B ≤ C · cost A` gives
  `2 · 2^λ · PRFadv ≤ cost A`, and `2^λ · 2^{-m} ≤ 1/2 ≤ cost A / 2`.) In bits: `I_F` has
  `min(m − 1, ⌊(λ' − log₂ C)/2⌋ − 1)` bits of security; the halving is the price of the squared
  advantage in `IndistBits` against the linear one in `WinBits`.
* `correct_of_isPRFMacImpl`: an implementation with the laws of `I_F` for a deterministic `F` is
  correct.

**Modelling choices.**

* `IsPRFMacImpl` states the laws on keys of `κ` bits and messages: `S(k, m)` is the law of
  `F(k, m)`, and the acceptance decision of `V(k, m, t)` is the law of `F(k, m) = t`. This is the
  interface to explicit machines built from the machine of `F`.
* The winning condition is the one of `Def_Foundations_MAC` (Attack Game 6.1): `(m, t)` is not a
  signed pair. The book's proof uses "`m` was not queried" (condition (6.5)); for a deterministic
  `F` the two agree, and `winsWith_le` derives the latter from the former against a random
  function.
* `ReductionLaw` is the law of the book's `B` against the PRF challenger for every deterministic
  function `g : {0,1}^n → {0,1}^m` (the functions of both experiments, `detFun_real`,
  `detFun_ideal`): `B` outputs `[true]` with the probability that `A` wins against the MAC of `g`.
  The book's `B` outputs `0` on a successful forgery and `1` otherwise; outputting `1` on success
  only flips the sign of the advantage. For a deterministic `g`, `B` may test either "`(m, t)` not
  signed" or "`m` not queried".
* The book's `B` is a PRF adversary with an oracle that runs `A` with an oracle. The core's
  oracle-inlining kit (`SigabaNeoStd.Machines.Inline`, `Machine.inlineOracleInit`) builds hosts
  without oracle channels (`Machine`, whose handler routines are closed machines), so it cannot
  build `B : Machine 1`; the reduction is therefore an interface with a cost factor `C`, as
  `StreamCipher.semanticallySecure_of_reduction` does.

**Open parts** (theorem nodes): the machines of `I_F` (`PRFMAC.macImpl_exists`) and the PRF
adversary with its cost factor (`PRFMAC.reduction_exists`, which needs inlining into a host with
an oracle channel).
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace PRFMAC

/-! ### Oracle runs: invariants and agreement on good states -/

section Generic

variable {Q σ α : Type}

/-- **Invariants of oracle runs.** If every answer of the oracle from a state satisfying `I` leads
to a state satisfying `I`, every final state of a run started in `I` satisfies `I`. -/
theorem runWith_support_inv (O : Q → StateT σ PMF (List Bool)) (I : σ → Prop)
    (h : ∀ q s, I s → ∀ y ∈ (O q s).support, I y.2)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s, I s → ∀ x ∈ (ProbOracleComp.runWith O P s).support, I x.2 := by
  induction P using ProbOracleComp.induction with
  | pure a =>
    intro s hs x hx
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    exact hs
  | sample_bind n cont ih =>
    intro s hs x hx
    rw [ProbOracleComp.runWith_sample_bind] at hx
    obtain ⟨i, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    exact ih i s hs x hx
  | query_bind q cont ih =>
    intro s hs x hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx
    obtain ⟨y, hy, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    exact ih y.1 y.2 (h q s hs y hy) x hx

/-- **Agreement on good states.** Two oracles under which bad states (`¬ G`) are absorbing, and
which give every good outcome from a good state the same probability, give every good final
outcome of a run the same probability. -/
theorem runWith_agree (O O' : Q → StateT σ PMF (List Bool)) (G : σ → Prop)
    (hO : ∀ q s, ¬ G s → ∀ y ∈ (O q s).support, ¬ G y.2)
    (hO' : ∀ q s, ¬ G s → ∀ y ∈ (O' q s).support, ¬ G y.2)
    (hag : ∀ q s, G s → ∀ y, G y.2 → O q s y = O' q s y)
    (P : ProbOracleComp (fun _ : Q => List Bool) α) :
    ∀ s x, G x.2 → ProbOracleComp.runWith O P s x = ProbOracleComp.runWith O' P s x := by
  induction P using ProbOracleComp.induction with
  | pure a => intro s x _; simp
  | sample_bind n cont ih =>
    intro s x hx
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.bind_apply,
      PMF.bind_apply]
    exact tsum_congr fun i => by rw [ih i s x hx]
  | query_bind q cont ih =>
    intro s x hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : G y.2
    · rw [ih y.1 y.2 x hx]
      by_cases hs : G s
      · rw [hag q s hs y hy]
      · have h1 : O q s y = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr fun hm => hO q s hs y hm hy
        have h2 : O' q s y = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr fun hm => hO' q s hs y hm hy
        rw [h1, h2]
    · have h1 : ProbOracleComp.runWith O (cont y.1) y.2 x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          runWith_support_inv O (fun s => ¬ G s) hO _ y.2 hy x hm hx
      have h2 : ProbOracleComp.runWith O' (cont y.1) y.2 x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          runWith_support_inv O' (fun s => ¬ G s) hO' _ y.2 hy x hm hx
      rw [h1, h2, mul_zero, mul_zero]

end Generic

/-! ### Guessing a random function at an untouched point -/

open Classical in
/-- The indicator `1` or `0` of a proposition, in `ℝ≥0∞`. -/
noncomputable def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  classical
  unfold ind; exact ite_eq_left_iff.mpr fun h' => absurd h h'

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  classical
  unfold ind; exact ite_eq_right_iff.mpr fun h' => absurd h' h

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  classical
  unfold ind; split_ifs <;> simp

theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := by
  by_cases hP : P
  · rw [ind_pos hP, ind_pos (h hP)]
  · rw [ind_neg hP]; exact zero_le

section Fresh

/-- Exchanging a sum over a finite type with a series. -/
theorem tsum_finsum_comm {γ δ : Type} [Fintype δ] (f : γ → δ → ℝ≥0∞) :
    ∑' r, ∑ d, f r d = ∑ d, ∑' r, f r d := by
  calc ∑' r, ∑ d, f r d = ∑' r, ∑' d, f r d := by
        congr 1; funext r; exact (tsum_fintype _).symm
    _ = ∑' d, ∑' r, f r d := tsum_comm
    _ = ∑ d, ∑' r, f r d := tsum_fintype _

variable {D R Q σ β : Type} [Fintype D] [DecidableEq D] [Fintype R]

/-- The sum over the pairs `(f, z)` of `h (f[d ↦ z])` is `|R|` times the sum of `h`. -/
theorem sum_update (d : D) (h : (D → R) → ℝ≥0∞) :
    ∑ f : D → R, ∑ z : R, h (Function.update f d z) = Fintype.card R * ∑ f : D → R, h f := by
  let e : Equiv.Perm ((D → R) × R) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 d p.2, p.1 d)) (by
      rintro ⟨f, z⟩
      simp)
  have h1 : ∑ f : D → R, ∑ z : R, h (Function.update f d z) =
      ∑ p : (D → R) × R, h (e p).1 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [h1, Equiv.sum_comp e (fun p => h p.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- **Guessing a random function at an untouched point.** Oracles `O f` indexed by a function
`f : D → R`, with "touched" points `T d s` of the states: touched points stay touched, and from a
state where `d` is untouched, the outcomes where `d` stays untouched have the same probability
under `f` and `f[d ↦ z]`. For `f ←R Funs[D, R]` and any program with a guess `(d, z)` computed
from its result, the probability that `d` is untouched at the end and `z = f(d)` is at most
`1 / |R|`. -/
theorem fresh_guess [Nonempty R] (O : (D → R) → Q → StateT σ PMF (List Bool)) (T : D → σ → Prop)
    (habs : ∀ f q s d, T d s → ∀ y ∈ (O f q s).support, T d y.2)
    (hloc : ∀ f q s d z, ¬ T d s → ∀ y, ¬ T d y.2 →
      O (Function.update f d z) q s y = O f q s y)
    (P : ProbOracleComp (fun _ : Q => List Bool) β) (s₀ : σ) (guess : β → Option (D × R)) :
    ∑ f : D → R, (Fintype.card (D → R) : ℝ≥0∞)⁻¹ *
      ∑' r, ProbOracleComp.runWith (O f) P s₀ r *
        ind (∃ d, guess r.1 = some (d, f d) ∧ ¬ T d r.2) ≤ (Fintype.card R : ℝ≥0∞)⁻¹ := by
  set μ := fun f => ProbOracleComp.runWith (O f) P s₀ with hμ
  let c : D → (D → R) → R → ℝ≥0∞ := fun d f z =>
    ∑' r, μ f r * ind (guess r.1 = some (d, z) ∧ ¬ T d r.2)
  -- Step 1: the event is covered by the events of the points `d`.
  have step1 : ∀ f : D → R, ∑' r, μ f r * ind (∃ d, guess r.1 = some (d, f d) ∧ ¬ T d r.2) ≤
      ∑ d, c d f (f d) := by
    intro f
    have : ∀ r, μ f r * ind (∃ d, guess r.1 = some (d, f d) ∧ ¬ T d r.2) ≤
        ∑ d, μ f r * ind (guess r.1 = some (d, f d) ∧ ¬ T d r.2) := by
      intro r
      rw [← Finset.mul_sum]
      gcongr
      by_cases hP : ∃ d, guess r.1 = some (d, f d) ∧ ¬ T d r.2
      · obtain ⟨d, hd⟩ := hP
        rw [ind_pos ⟨d, hd⟩]
        calc (1 : ℝ≥0∞) = ind (guess r.1 = some (d, f d) ∧ ¬ T d r.2) := (ind_pos hd).symm
          _ ≤ _ := Finset.single_le_sum
                (f := fun d => ind (guess r.1 = some (d, f d) ∧ ¬ T d r.2))
                (fun _ _ => zero_le) (Finset.mem_univ d)
      · rw [ind_neg hP]; exact zero_le
    calc _ ≤ ∑' r, ∑ d, μ f r * ind (guess r.1 = some (d, f d) ∧ ¬ T d r.2) :=
          tsum_le_tsum this
      _ = ∑ d, c d f (f d) := tsum_finsum_comm _
  -- Step 2: `c d f z` does not depend on `f d`.
  have step2 : ∀ d f z z', c d (Function.update f d z') z = c d f z := by
    intro d f z z'
    refine tsum_congr fun r => ?_
    by_cases hr : T d r.2
    · rw [ind_neg (fun h => h.2 hr), mul_zero, mul_zero]
    · have := runWith_agree (O (Function.update f d z')) (O f) (fun s => ¬ T d s)
        (fun q s hs y hy => not_not.mpr (habs _ q s d (not_not.mp hs) y hy))
        (fun q s hs y hy => not_not.mpr (habs _ q s d (not_not.mp hs) y hy))
        (fun q s hs y hy => hloc f q s d z' hs y hy) P s₀ r hr
      simp only [hμ]
      rw [this]
  -- Step 3: averaging over the value at `d`.
  have hR0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by
    have := Fintype.card_pos (α := R); exact_mod_cast this.ne'
  have hRt : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have step3 : ∀ d, ∑ f : D → R, c d f (f d) =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ f : D → R, ∑ z, c d f z := by
    intro d
    have e : ∑ f : D → R, ∑ z, c d f z = Fintype.card R * ∑ f : D → R, c d f (f d) := by
      rw [← sum_update d (fun g => c d g (g d))]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [Function.update_self]
      rw [step2]
    rw [e, ← mul_assoc, ENNReal.inv_mul_cancel hR0 hRt, one_mul]
  -- Step 4: the guesses of one run are disjoint events.
  have step4 : ∀ f : D → R, ∑ d, ∑ z, c d f z ≤ 1 := by
    intro f
    have hin : ∀ r : β × σ, ∑ d, ∑ z, ind (guess r.1 = some (d, z) ∧ ¬ T d r.2) ≤ 1 := by
      intro r
      rcases hg : guess r.1 with _ | ⟨d₀, z₀⟩
      · simp [ind_neg]
      · rw [Finset.sum_eq_single d₀ (fun d _ hd => Finset.sum_eq_zero fun z _ =>
            ind_neg (by
              rintro ⟨h, -⟩
              injection h with h
              injection h with h1 h2
              exact hd h1.symm))
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single z₀ (fun z _ hz => ind_neg (by
              rintro ⟨h, -⟩
              injection h with h
              injection h with h1 h2
              exact hz h2.symm))
          (fun h => absurd (Finset.mem_univ _) h)]
        exact ind_le_one _
    calc ∑ d, ∑ z, c d f z
        = ∑' r : β × σ, μ f r * ∑ d, ∑ z, ind (guess r.1 = some (d, z) ∧ ¬ T d r.2) := by
          simp only [c, Finset.mul_sum]
          rw [tsum_finsum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [tsum_finsum_comm]
      _ ≤ ∑' r : β × σ, μ f r * 1 := tsum_le_tsum fun r => by gcongr; exact hin r
      _ = 1 := by simp
  have hK0 : (Fintype.card (D → R) : ℝ≥0∞) ≠ 0 := by
    have := Fintype.card_pos (α := D → R); exact_mod_cast this.ne'
  have hKt : (Fintype.card (D → R) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc _ ≤ ∑ f : D → R, (Fintype.card (D → R) : ℝ≥0∞)⁻¹ * ∑ d, c d f (f d) :=
        Finset.sum_le_sum fun f _ => by gcongr; exact step1 f
    _ = (Fintype.card (D → R) : ℝ≥0∞)⁻¹ * ∑ d, ∑ f : D → R, c d f (f d) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Fintype.card (D → R) : ℝ≥0∞)⁻¹ * ((Fintype.card R : ℝ≥0∞)⁻¹ *
          ∑ f : D → R, ∑ d, ∑ z, c d f z) := by
        simp only [step3]
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (D → R) : ℝ≥0∞)⁻¹ * ((Fintype.card R : ℝ≥0∞)⁻¹ *
          ∑ _f : D → R, 1) := by
        gcongr with f
        exact step4 f
    _ = (Fintype.card R : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hK0 hKt, mul_one]

end Fresh

/-! ### The MAC of a PRF -/

/-- The parameters of the MAC `I_F` of a PRF over `({0,1}^κ, {0,1}^n, {0,1}^m)`, at `λ` bits:
keys of `κ` bits, messages of exactly `n` bits. -/
def params (secBits keyLen inLen : ℕ) : MAC.Params :=
  { secBits := secBits, keyLen := keyLen, msgLens := {inLen} }

/-- The parameters of the PRF, at `λ'` bits. -/
def prfParams (secBits keyLen inLen outLen : ℕ) : PRF.Params :=
  { secBits := secBits, keyLen := keyLen, inLen := inLen, outLen := outLen }

theorem isMsg_params {secBits keyLen inLen : ℕ} {x : List Bool} :
    MAC.IsMsg (params secBits keyLen inLen) x ↔ x.length = inLen := by
  simp [MAC.IsMsg, HasLen, params]

/-- **The laws of the MAC `I_F`.** On every key of `κ` bits and every message `m`, `S(k, m)` is
the law of `F(k, m)`, and `V(k, m, t)` accepts with the law of the decision `F(k, m) = t`. -/
def IsPRFMacImpl (pM : MAC.Params) (pF : PRF.Params) (f : Impl PRF.sig) (impl : Impl MAC.sig) :
    Prop :=
  ∀ k : List Bool, k.length = pM.keyLen → ∀ x, MAC.IsMsg pM x →
    MAC.sign pM impl k x = PRF.eval pF f k x ∧
      ∀ t, MAC.accepts pM impl k x t = (PRF.eval pF f k x).map fun y => decide (y = t)

/-- **Correctness**: a MAC implementation with the laws of `I_F`, for a deterministic `F`
(`F(k, x)` a point mass), is correct. -/
theorem correct_of_isPRFMacImpl (pM : MAC.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl MAC.sig) (h : IsPRFMacImpl pM pF f impl)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) : MAC.Correct pM impl := by
  intro k m hk hm
  obtain ⟨y, hy⟩ := hdet k m
  unfold MAC.honestLaw
  rw [(h k hk m hm).1, hy, PMF.pure_bind, (h k hk m hm).2 y, hy, PMF.pure_map]
  simp

/-! ### Attack Game 6.1 with an arbitrary tagging function -/

/-- The signing oracle of Attack Game 6.1 with the tagging law `sgn` (`S(k, ·)` in the attack
game). -/
noncomputable def gameOracle (pM : MAC.Params) (sgn : List Bool → PMF (List Bool)) :
    Fin 1 × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) := fun q signed =>
  if MAC.IsMsg pM q.2 then (sgn q.2).map fun t => (t, signed ++ [(q.2, t)])
  else PMF.pure ([], signed)

/-- The winning condition of Attack Game 6.1 with the acceptance law `acc` (`V(k, ·, ·)`). -/
noncomputable def winsWith (pM : MAC.Params) (acc : List Bool → List Bool → PMF Bool)
    (signed : List (List Bool × List Bool)) (w : List Bool) : PMF Bool :=
  match decodeArgs 2 w with
  | some [m, t] => if MAC.IsMsg pM m ∧ (m, t) ∉ signed then acc m t else PMF.pure false
  | _ => PMF.pure false

/-- Attack Game 6.1 with the tagging law `sgn` and the acceptance law `acc`. -/
noncomputable def forgeWith (pM : MAC.Params) (sgn : List Bool → PMF (List Bool))
    (acc : List Bool → List Bool → PMF Bool) (A : Machine 1) : PMF Bool :=
  (A.runWith (gameOracle pM sgn) (MAC.paramsWord pM) []).bind fun r =>
    winsWith pM acc r.2 r.1

/-- Attack Game 6.1 is `forgeWith` with `S(k, ·)` and `V(k, ·, ·)`, for `k ←R K`. -/
theorem forgeExp_eq_forgeWith (pM : MAC.Params) (impl : Impl MAC.sig) (A : Machine 1) :
    MAC.forgeExp pM impl A = (uniformWord pM.keyLen).bind fun k =>
      forgeWith pM (MAC.sign pM impl k) (MAC.accepts pM impl k) A := rfl

/-- `forgeWith` reads the laws only on messages. -/
theorem forgeWith_congr (pM : MAC.Params) {sgn sgn' : List Bool → PMF (List Bool)}
    {acc acc' : List Bool → List Bool → PMF Bool} (hs : ∀ x, MAC.IsMsg pM x → sgn x = sgn' x)
    (ha : ∀ x t, MAC.IsMsg pM x → acc x t = acc' x t) (A : Machine 1) :
    forgeWith pM sgn acc A = forgeWith pM sgn' acc' A := by
  have h1 : gameOracle pM sgn = gameOracle pM sgn' := by
    funext q signed
    unfold gameOracle
    split_ifs with hq
    · rw [hs _ hq]
    · rfl
  have h2 : winsWith pM acc = winsWith pM acc' := by
    funext signed w
    unfold winsWith
    split
    · split_ifs with hc
      · exact ha _ _ hc.1
      · rfl
    · rfl
  unfold forgeWith
  rw [h1, h2]

/-- The acceptance law of the MAC of a function law `g`: the decision `g(m) = t`. -/
noncomputable def accLaw (g : List Bool → PMF (List Bool)) (m t : List Bool) : PMF Bool :=
  (g m).map fun y => decide (y = t)

/-- Attack Game 6.1 against the MAC of the function `g`: tags `g(m)`, verification
`g(m) = t`. -/
noncomputable def gameWith (pM : MAC.Params) (g : List Bool → PMF (List Bool)) (A : Machine 1) :
    PMF Bool :=
  forgeWith pM g (accLaw g) A

/-- **Game 0**: Attack Game 6.1 against an implementation with the laws of `I_F` is the game
against the MAC of `f = F(k, ·)`, `k ←R K`. -/
theorem forgeExp_eq_real (pM : MAC.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl MAC.sig) (h : IsPRFMacImpl pM pF f impl) (hkey : pM.keyLen = pF.keyLen)
    (A : Machine 1) :
    MAC.forgeExp pM impl A = (PRF.realFun pF f).bind fun g => gameWith pM g A := by
  rw [forgeExp_eq_forgeWith, PRF.realFun, PMF.bind_map, ← hkey]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hk' : k.length = pM.keyLen := BitString.length_of_mem_support_uniformList hk
  exact forgeWith_congr pM (fun x hx => (h k hk' x hx).1) (fun x t hx => (h k hk' x hx).2 t) A

/-! ### The reduction -/

/-- `g` is a deterministic function from `{0,1}^n` to `{0,1}^m`: on every word of `n` bits a
point mass on a word of `m` bits. -/
def DetFun (n m : ℕ) (g : List Bool → PMF (List Bool)) : Prop :=
  ∀ x : List Bool, x.length = n → ∃ y, y.length = m ∧ g x = PMF.pure y

/-- **The law of the PRF adversary** `B` of `A`: against the PRF challenger answering with any
deterministic function `g : {0,1}^n → {0,1}^m`, `B` outputs `[true]` with the probability that
`A` wins Attack Game 6.1 against the MAC of `g`. (The book's `B` forwards `A`'s signing queries,
then queries the forgery's message `m` and compares the answer with the forged tag.) -/
def ReductionLaw (pM : MAC.Params) (pF : PRF.Params) (A : Machine 1) (B : Machine 1) : Prop :=
  ∀ g, DetFun pF.inLen pF.outLen g →
    (B.runWith (PRF.evalOracle pF.inLen g) (PRF.paramsWord pF) ()).toOuterMeasure
        {x | x.1 = [true]} =
      (gameWith pM g A).toOuterMeasure {b | b = true}

/-- A PRF adversary with the reduction law outputs `1` in the PRF experiment with `f ← fLaw` with
the probability that `A` wins against the MAC of `f`. -/
theorem outputsOne_prfExp (pM : MAC.Params) (pF : PRF.Params) (A B : Machine 1)
    (hB : ReductionLaw pM pF A B) (fLaw : PMF (List Bool → PMF (List Bool)))
    (hf : ∀ g ∈ fLaw.support, DetFun pF.inLen pF.outLen g) :
    outputsOne (PRF.prfExp pF fLaw B) = prob (fLaw.bind fun g => gameWith pM g A) (· = true) := by
  unfold outputsOne prob PRF.prfExp
  congr 1
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ fLaw.support
  · rw [hB g (hf g hg)]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hg, zero_mul, zero_mul]

/-- The functions `F(k, ·)` of a well-formed deterministic PRF are deterministic functions
`{0,1}^n → {0,1}^m`. -/
theorem detFun_real (pF : PRF.Params) (f : Impl PRF.sig) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) :
    ∀ g ∈ (PRF.realFun pF f).support, DetFun pF.inLen pF.outLen g := by
  intro g hg x hx
  obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  obtain ⟨y, hy⟩ := hdet k x
  refine ⟨y, hWF k x (BitString.length_of_mem_support_uniformList hk) hx y ?_, hy⟩
  rw [hy]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- The random functions of Experiment `1` are deterministic functions `{0,1}^n → {0,1}^m`. -/
theorem detFun_ideal (pF : PRF.Params) :
    ∀ g ∈ (PRF.idealFun pF).support, DetFun pF.inLen pF.outLen g := by
  intro g hg x _
  obtain ⟨F, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  exact ⟨_, PRF.funWord_length _, rfl⟩

/-! ### Game 1: forging against a random function -/

/-- The points of `{0,1}^n` touched by the signing queries recorded in `signed`. -/
def Touched (n : ℕ) (d : Fin n → Bool) (signed : List (List Bool × List Bool)) : Prop :=
  ∃ e ∈ signed, e.1.length = n ∧ PRF.wordFun n e.1 = d

/-- The guess of a forgery `encodeTuple [m, t]`: the point `m` and the value `t`. -/
noncomputable def guessOf (n m : ℕ) (w : List Bool) : Option ((Fin n → Bool) × (Fin m → Bool)) :=
  match decodeArgs 2 w with
  | some [x, t] => some (PRF.wordFun n x, PRF.wordFun m t)
  | _ => none

/-- The invariant of the signed pairs against the MAC of `f`: every pair is `(x, f(x))` with
`|x| = n`. -/
def SignedInv {n m : ℕ} (F : PRF.Funs n m) (signed : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ signed, e.1.length = n ∧ e.2 = PRF.funWord (F (PRF.wordFun n e.1))

theorem wordFun_inj {n : ℕ} {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    (h : PRF.wordFun n x = PRF.wordFun n x') : x = x' := by
  rw [← PRF.funWord_wordFun x, ← PRF.funWord_wordFun x', hx, hx', h]

/-- **A winning forgery against a random function guesses `f` at an untouched point.** -/
theorem winsWith_le {n m : ℕ} (pM : MAC.Params) (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = n)
    (F : PRF.Funs n m) (signed : List (List Bool × List Bool)) (hinv : SignedInv F signed)
    (w : List Bool) :
    winsWith pM (accLaw (PRF.applyFun F)) signed w true ≤
      ind (∃ d, guessOf n m w = some (d, F d) ∧ ¬ Touched n d signed) := by
  unfold winsWith guessOf
  rcases hw : decodeArgs 2 w with _ | ⟨_ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (simp only [PMF.pure_apply, Bool.true_eq_false, ite_false]; exact zero_le)
  simp only
  by_cases hc : MAC.IsMsg pM x ∧ (x, t) ∉ signed
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    by_cases ht : PRF.funWord (F (PRF.wordFun n x)) = t
    · have h1 : some (PRF.wordFun n x, PRF.wordFun m t) =
          some (PRF.wordFun n x, F (PRF.wordFun n x)) := by
        rw [← ht, PRF.wordFun_funWord]
      have h2 : ¬ Touched n (PRF.wordFun n x) signed := by
        rintro ⟨e, he, hel, hed⟩
        obtain ⟨-, he2⟩ := hinv e he
        have hxe : e.1 = x := wordFun_inj hel ((hmsg x).mp hc.1) hed
        apply hc.2
        have : e = (x, t) := by
          rw [Prod.ext_iff]
          exact ⟨hxe, by rw [he2, hxe, ht]⟩
        rw [← this]
        exact he
      rw [ind_pos ⟨PRF.wordFun n x, h1, h2⟩]
      exact PMF.coe_le_one _ _
    · have : accLaw (PRF.applyFun F) x t true = 0 := by
        simp [accLaw, PRF.applyFun, ht]
      rw [this]
      exact zero_le
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp

/-- The signed pairs against the MAC of `f` satisfy the invariant. -/
theorem signedInv_run {n m : ℕ} (pM : MAC.Params) (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = n)
    (F : PRF.Funs n m) (A : Machine 1) :
    ∀ r ∈ (A.runWith (gameOracle pM (PRF.applyFun F)) (MAC.paramsWord pM) []).support,
      SignedInv F r.2 := by
  refine runWith_support_inv _ (SignedInv F) ?_ _ [] (fun e he => by simp at he)
  intro q s hs y hy
  unfold gameOracle at hy
  split_ifs at hy with hq
  · simp only [PRF.applyFun, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    subst hy
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hs e he
    · simp only [List.mem_singleton] at he
      subst he
      exact ⟨(hmsg _).mp hq, rfl⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact hs

/-- **Game 1**: against a random function `f ←R Funs[{0,1}^n, {0,1}^m]`, any adversary wins
Attack Game 6.1 with probability at most `2^{-m}` (the book's `Pr[W₁] ≤ 1/|Y|`). -/
theorem ideal_le (pM : MAC.Params) (pF : PRF.Params)
    (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = pF.inLen) (A : Machine 1) :
    ((PRF.idealFun pF).bind fun g => gameWith pM g A) true ≤ ((2 : ℝ≥0∞) ^ pF.outLen)⁻¹ := by
  set n := pF.inLen
  set m := pF.outLen
  have hcard : (Fintype.card (Fin m → Bool) : ℝ≥0∞) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  refine le_trans ?_ (fresh_guess (fun F => gameOracle pM (PRF.applyFun F)) (Touched n) ?_ ?_
    (A.machine.runOracle A.time (MAC.paramsWord pM)) [] (guessOf n m))
  · rw [PRF.idealFun, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_le_sum fun F _ => ?_
    rw [Cslib.Probability.PMF.uniformOfFintype_apply]
    gcongr
    unfold Function.comp gameWith forgeWith
    rw [PMF.bind_apply]
    refine tsum_le_tsum fun r => ?_
    by_cases hr : r ∈ (A.runWith (gameOracle pM (PRF.applyFun F)) (MAC.paramsWord pM) []).support
    · exact mul_le_mul_right (winsWith_le pM hmsg F r.2 (signedInv_run pM hmsg F A r hr) r.1) _
    · have h0 := (PMF.apply_eq_zero_iff _ _).mpr hr
      rw [h0, zero_mul]
      exact zero_le
  · intro F q s d hs y hy
    obtain ⟨e, he, h⟩ := hs
    refine ⟨e, ?_, h⟩
    unfold gameOracle at hy
    split_ifs at hy with hq
    · simp only [PRF.applyFun, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      subst hy
      exact List.mem_append_left _ he
    · rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact he
  · intro F q s d z hs y hy
    unfold gameOracle
    split_ifs with hq
    · simp only [PRF.applyFun, PMF.pure_map, PMF.pure_apply]
      by_cases hd : PRF.wordFun n q.2 = d
      · have h1 : ∀ a, y ≠ (a, s ++ [(q.2, a)]) := by
          rintro a rfl
          exact hy ⟨(q.2, a), List.mem_append_right _ (List.mem_singleton_self _),
            (hmsg _).mp hq, hd⟩
        simp [h1]
      · rw [Function.update_of_ne hd]
    · rfl


/-- Game 1 as a probability: `Pr[W₁] ≤ 2^{-m}`. -/
theorem prob_ideal_le (pM : MAC.Params) (pF : PRF.Params)
    (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = pF.inLen) (A : Machine 1) :
    prob ((PRF.idealFun pF).bind fun g => gameWith pM g A) (· = true) ≤ (1 / 2) ^ pF.outLen := by
  unfold prob
  have hset : {b : Bool | b = true} = {true} := rfl
  rw [hset, PMF.toOuterMeasure_apply_singleton]
  have h := ideal_le pM pF hmsg A
  have hne : ((2 : ℝ≥0∞) ^ pF.outLen)⁻¹ ≠ ⊤ := by simp
  calc _ ≤ (((2 : ℝ≥0∞) ^ pF.outLen)⁻¹).toReal := ENNReal.toReal_mono hne h
    _ = (1 / 2) ^ pF.outLen := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div, inv_pow]

/-- **The bound of Theorem 6.2**: `MACadv[A, I_F] ≤ PRFadv[B, F] + 2^{-m}` for a PRF adversary `B`
with the reduction law. -/
theorem macAdv_le (pM : MAC.Params) (pF : PRF.Params) (f : Impl PRF.sig) (impl : Impl MAC.sig)
    (h : IsPRFMacImpl pM pF f impl) (hkey : pM.keyLen = pF.keyLen)
    (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = pF.inLen) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (A B : Machine 1)
    (hB : ReductionLaw pM pF A B) :
    prob (MAC.forgeExp pM impl A) (· = true) ≤
      |outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) -
          outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)| + (1 / 2) ^ pF.outLen := by
  rw [forgeExp_eq_real pM pF f impl h hkey A,
    ← outputsOne_prfExp pM pF A B hB _ (detFun_real pF f hWF hdet)]
  have hi : outputsOne (PRF.prfExp pF (PRF.idealFun pF) B) ≤ (1 / 2) ^ pF.outLen := by
    rw [outputsOne_prfExp pM pF A B hB _ (detFun_ideal pF)]
    exact prob_ideal_le pM pF hmsg A
  have := le_abs_self (outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) B))
  linarith

/-- **Theorem 6.2, given the reduction.** If `F` is well formed, deterministic and secure with `λ'`
bits, and every MAC adversary `A` has a PRF adversary `B` with the reduction law and
`cost B ≤ C · cost A`, then the MAC `I_F` is secure with `λ` bits as soon as
`2^(2λ + 2) · C ≤ 2^λ'` and `λ + 1 ≤ m` (tags of `m` bits). -/
theorem secure_of_reduction (pM : MAC.Params) (pF : PRF.Params) (f : Impl PRF.sig)
    (impl : Impl MAC.sig) (h : IsPRFMacImpl pM pF f impl) (hkey : pM.keyLen = pF.keyLen)
    (hmsg : ∀ x, MAC.IsMsg pM x ↔ x.length = pF.inLen) (hWF : PRF.WellFormed pF f)
    (hdet : ∀ k x, ∃ y, PRF.eval pF f k x = PMF.pure y) (hSec : PRF.Secure pF f) (C : ℕ)
    (hC : 2 ^ (2 * pM.secBits + 2) * C ≤ 2 ^ pF.secBits) (hm : pM.secBits + 1 ≤ pF.outLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1, ReductionLaw pM pF A B ∧ B.cost ≤ C * A.cost) :
    MAC.Secure pM impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hadv := macAdv_le pM pF f impl h hkey hmsg hWF hdet A B hB
  set a := outputsOne (PRF.prfExp pF (PRF.realFun pF f) B) -
    outputsOne (PRF.prfExp pF (PRF.idealFun pF) B)
  set P := prob (MAC.forgeExp pM impl A) (· = true)
  set c : ℝ := (A.cost : ℝ) with hcdef
  have hsec : (2 : ℝ) ^ pF.secBits * a ^ 2 ≤ C * c := by
    have h1 := hSec B
    unfold IndistBits at h1
    exact h1.trans (by rw [hcdef]; exact_mod_cast hc)
  have hc1 : (1 : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Machine.one_le_cost A
  have hCpos : (0 : ℝ) < C := by
    have h1 : 1 ≤ B.cost := Machine.one_le_cost _
    have : 0 < C * A.cost := by omega
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hC' : (2 : ℝ) ^ (2 * pM.secBits) * 4 * C ≤ 2 ^ pF.secBits := by
    have := (Nat.cast_le (α := ℝ)).mpr hC
    push_cast at this
    rw [pow_add] at this
    linarith
  -- `(2 · 2^λ · |a|)² = 4 · 2^(2λ) · a² ≤ c ≤ c²`.
  have k1 : (2 : ℝ) ^ (2 * pM.secBits) * 4 * a ^ 2 ≤ c := by
    have h1 : (2 : ℝ) ^ (2 * pM.secBits) * 4 * a ^ 2 * C ≤ c * C := by
      have := mul_le_mul_of_nonneg_right hC' (sq_nonneg a)
      nlinarith
    exact le_of_mul_le_mul_right h1 hCpos
  have hpow : (0 : ℝ) ≤ 2 ^ pM.secBits := by positivity
  have k2 : 2 * 2 ^ pM.secBits * |a| ≤ c := by
    have hsq : (2 * 2 ^ pM.secBits * |a|) ^ 2 ≤ c ^ 2 := by
      have e : (2 * (2 : ℝ) ^ pM.secBits * |a|) ^ 2 = (2 : ℝ) ^ (2 * pM.secBits) * 4 * a ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm pM.secBits 2]
        ring
      rw [e]
      nlinarith
    have hnn : 0 ≤ 2 * (2 : ℝ) ^ pM.secBits * |a| := by positivity
    nlinarith
  have k3 : (2 : ℝ) ^ pM.secBits * (1 / 2) ^ pF.outLen ≤ 1 / 2 := by
    have h1 : ((1 : ℝ) / 2) ^ pF.outLen ≤ (1 / 2) ^ (pM.secBits + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h2 : (2 : ℝ) ^ pM.secBits * (1 / 2) ^ (pM.secBits + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc _ ≤ (2 : ℝ) ^ pM.secBits * (1 / 2) ^ (pM.secBits + 1) :=
          mul_le_mul_of_nonneg_left h1 hpow
      _ = 1 / 2 := h2
  unfold WinBits
  calc (2 : ℝ) ^ pM.secBits * P ≤ 2 ^ pM.secBits * (|a| + (1 / 2) ^ pF.outLen) :=
        mul_le_mul_of_nonneg_left hadv hpow
    _ ≤ c := by nlinarith

/-! ### At the parameters of Theorem 6.2 -/

/-- **Theorem 6.2 at the parameters `params λ κ n`, `prfParams λ' κ n m`, given the reduction.** -/
theorem secure_params (secBits secBits' keyLen inLen outLen : ℕ) (f : Impl PRF.sig)
    (impl : Impl MAC.sig)
    (h : IsPRFMacImpl (params secBits keyLen inLen) (prfParams secBits' keyLen inLen outLen) f impl)
    (hWF : PRF.WellFormed (prfParams secBits' keyLen inLen outLen) f)
    (hdet : ∀ k x, ∃ y, PRF.eval (prfParams secBits' keyLen inLen outLen) f k x = PMF.pure y)
    (hSec : PRF.Secure (prfParams secBits' keyLen inLen outLen) f) (C : ℕ)
    (hC : 2 ^ (2 * secBits + 2) * C ≤ 2 ^ secBits') (hm : secBits + 1 ≤ outLen)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1,
      ReductionLaw (params secBits keyLen inLen) (prfParams secBits' keyLen inLen outLen) A B ∧
        B.cost ≤ C * A.cost) :
    MAC.Secure (params secBits keyLen inLen) impl :=
  secure_of_reduction _ _ f impl h rfl (fun _ => isMsg_params) hWF hdet hSec C hC hm hred

/-- The message space of `params λ κ n` is not empty (the word `0^n`). -/
theorem isMsg_params_replicate (secBits keyLen inLen : ℕ) :
    MAC.IsMsg (params secBits keyLen inLen) (List.replicate inLen false) := by
  rw [isMsg_params]; exact List.length_replicate

end PRFMAC

end Foundations
