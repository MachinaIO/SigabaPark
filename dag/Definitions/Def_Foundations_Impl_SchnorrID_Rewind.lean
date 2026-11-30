import Definitions.Def_Foundations_Impl_SchnorrID_Fork
import Definitions.Def_Foundations_Impl_DLHash

/-!
# The rewinding bound for Schnorr's identification protocol (Lemma 19.2, Theorem 19.1)

Boneh–Shoup (v0.6), Lemma 19.2 (the rewinding lemma, p. 758) and the proof of Theorem 19.1
(pp. 757–760), at the level of laws, for an impersonator `A : Machine 3` in the direct attack
(Attack Game 18.1) on an implementation with Schnorr's laws (`SchnorrID.Laws`).

**The forked experiment** `forkOut P p ℓ impl A α` (the DL adversary `B` of the proof, steps 1–5
and the extraction, on the instance `u = g^α`): run `A` on `vk = g^α` against the recording
challenger until it opens the impersonation attempt with a commitment `u_t` (`firstAt`, the split
of `Def_Foundations_Impl_SchnorrID_Split`); draw two independent uniform challenges
`c, c' ∈ {0,1}^ℓ`; run the **same continuation** of `A` (rewinding: `A`'s configuration at the
attempt is shared) once with `c` and once with `c'`, each with fresh coins; if both runs are won and
`c ≠ c'`, output `extWord` of the two recorded responses (`Δα / Δc`), else nothing.

**Results.**
* `twice_le_forkOut`: whenever the rewinding experiment succeeds, the output is `sc α`, the
  discrete log (special soundness, `extWord_eq`).
* `rewinding_bound`: with `ε_u = E_{α ←R Z_q} Pr[A wins on vk = g^α]` and `N = 2^ℓ`,
  `ε_u² − ε_u / N ≤ E_α Pr[forkOut α = sc α]` (Lemma 19.2 through
  `Cslib.Probability.Rewinding.sq_sub_le_twice`, with the first stage `α` and `A`'s run up to the
  attempt, the second stage `A`'s continuation with fresh coins).
* `prob_exp_le`: the real game draws `α` with the fair-coin sampler; its winning probability is at
  most `(1 + q / 2^t) · ε_u` (`NumberKit.expSampler_le`).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

/-- The program of `A` on the parameters and `vk` (its run against a challenger is
`ProbOracleComp.runWith`, `Machine.runWith`). -/
noncomputable def progOf (p : ID.Params) (A : Machine 3) (vk : List Bool) :
    Split.Prog Q3 (List Bool) (List Bool) :=
  A.machine.runOracle A.time (encodeTuple [ID.paramsWord p, vk])

section Fork

variable (P : ZpParams) (p : ID.Params) (ℓ : ℕ) (impl : Impl ID.sig) (A : Machine 3)

/-- The first stage on `vk = g^α`: `A` runs until it opens the impersonation attempt. -/
noncomputable def firstAt (α : ℕ) :
    PMF (Split.Outcome Q3 (List Bool) RState (List Bool)) :=
  Split.splitRun (orec p impl (vkOf P α) (sc P α)) stopQ (progOf p A (vkOf P α)) ({}, none)

/-- The second stage: `A`'s continuation on the challenge `c`, with fresh coins. -/
noncomputable def ansAt (α : ℕ) :
    Split.Outcome Q3 (List Bool) RState (List Bool) → Chal ℓ → PMF (List Bool × RState) :=
  Split.answer (orec p impl (vkOf P α) (sc P α)) ansF updF

/-- The uniform challenges. -/
noncomputable abbrev unifC : PMF (Chal ℓ) := Probability.PMF.uniformOfFintype (Chal ℓ)

/-- The result of the two runs: if both are won with distinct challenges, the extracted word. -/
noncomputable def forkResult (o : Split.Outcome Q3 (List Bool) RState (List Bool)) (c c' : Chal ℓ)
    (x x' : List Bool × RState) : Option (List Bool) :=
  if Split.okW winW o c x && Split.okW winW o c' x' && c != c' then
    some (extWord P (List.ofFn c) (x.2.2.getD []) (List.ofFn c') (x'.2.2.getD []))
  else none

/-- **The forked experiment** of the proof of Theorem 19.1 on the instance `g^α`: one first stage,
two challenges, two continuations, extraction. -/
noncomputable def forkOut (α : ℕ) : PMF (Option (List Bool)) :=
  (firstAt P p impl A α).bind fun o => (unifC ℓ).bind fun c => (unifC ℓ).bind fun c' =>
    (ansAt P p ℓ impl α o c).bind fun x => (ansAt P p ℓ impl α o c').map fun x' =>
      forkResult P ℓ o c c' x x'

end Fork

theorem twice_eq {S T A : Type} [DecidableEq T] (first : PMF S) (ch : S → PMF T)
    (ans : S → T → PMF A) (ok : S → T → A → Bool) :
    Probability.Rewinding.twice first ch ans ok =
      first.bind fun s => (ch s).bind fun t => (ch s).bind fun t' => (ans s t).bind fun a =>
        (ans s t').map fun a' => (ok s t a && ok s t' a' && t != t') := rfl

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- **A successful rewinding yields the discrete log.** -/
theorem twice_le_forkOut (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hl : Laws P p ℓ t impl)
    (A : Machine 3) {α : ℕ} (hα : α < P.q) :
    Probability.Rewinding.twice (firstAt P p impl A α) (fun _ => unifC ℓ) (ansAt P p ℓ impl α)
        (Split.okW winW) true ≤ forkOut P p ℓ impl A α (some (sc P α)) := by
  have hmap : Probability.Rewinding.twice (firstAt P p impl A α) (fun _ => unifC ℓ)
      (ansAt P p ℓ impl α) (Split.okW winW) = (forkOut P p ℓ impl A α).map Option.isSome := by
    rw [twice_eq, forkOut]
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1; funext o; congr 1; funext c; congr 1; funext c'; congr 1; funext x
    congr 1; funext x'
    simp only [Function.comp_apply, forkResult]
    cases hb : (Split.okW winW o c x && Split.okW winW o c' x' && c != c') <;> simp
  rw [hmap, Split.map_apply_true, ← PMF.toOuterMeasure_apply_singleton]
  refine PMF.toOuterMeasure_mono _ fun r ⟨hr1, hr2⟩ => ?_
  simp only [Set.mem_ofPred_eq] at hr1
  simp only [Set.mem_singleton_iff]
  simp only [forkOut, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr2
  obtain ⟨o, ho, c, -, c', -, x, hx, x', hx', rfl⟩ := hr2
  simp only [forkResult] at hr1 ⊢
  split_ifs at hr1 ⊢ with hok
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨h1, h2⟩, hne⟩ := hok
    rcases o with y | ⟨q, sr, k⟩
    · exact absurd h1 (by simp [Split.okW])
    · have hw : winW x = true := h1
      have hw' : winW x' = true := h2
      obtain ⟨z, hz, ha⟩ := acc_of_answer hl α _ q sr k ho c x hx hw
      obtain ⟨z', hz', ha'⟩ := acc_of_answer hl α _ q sr k ho c' x' hx' hw'
      rw [hz, hz', Option.getD_some, Option.getD_some]
      exact congrArg some (extWord_eq hv hα hcq (by simp) (by simp)
        (fun h => hne (List.ofFn_injective h)) ha ha')
  · simp at hr1

/-! ### The joint first stage `α ←R Z_q`, then `A` up to the attempt -/

section Joint

variable (P p ℓ impl) (A : Machine 3)

/-- The joint first stage: `α ←R Z_q` and `A`'s run on `g^α` up to the attempt. -/
noncomputable def firstJ : PMF (ℕ × Split.Outcome Q3 (List Bool) RState (List Bool)) :=
  (uniformZ P.q).bind fun α => (firstAt P p impl A α).map fun o => (α, o)

/-- The joint second stage. -/
noncomputable def ansJ (ao : ℕ × Split.Outcome Q3 (List Bool) RState (List Bool)) (c : Chal ℓ) :
    PMF (List Bool × RState) :=
  ansAt P p ℓ impl ao.1 ao.2 c

/-- The joint test. -/
def okJ (ao : ℕ × Split.Outcome Q3 (List Bool) RState (List Bool)) (c : Chal ℓ)
    (x : List Bool × RState) : Bool :=
  Split.okW winW ao.2 c x

theorem once_firstJ :
    Probability.Rewinding.once (firstJ P p impl A) (fun _ => unifC ℓ) (ansJ P p ℓ impl) (okJ ℓ) =
      (uniformZ P.q).bind fun α => Probability.Rewinding.once (firstAt P p impl A α)
        (fun _ => unifC ℓ) (ansAt P p ℓ impl α) (Split.okW winW) := by
  simp only [Split.once_eq, firstJ, PMF.bind_bind, PMF.bind_map]
  rfl

theorem twice_firstJ :
    Probability.Rewinding.twice (firstJ P p impl A) (fun _ => unifC ℓ) (ansJ P p ℓ impl) (okJ ℓ) =
      (uniformZ P.q).bind fun α => Probability.Rewinding.twice (firstAt P p impl A α)
        (fun _ => unifC ℓ) (ansAt P p ℓ impl α) (Split.okW winW) := by
  simp only [twice_eq, firstJ, PMF.bind_bind, PMF.bind_map]
  rfl

/-- The probability that `A` wins on `vk = g^α` (with the recording challenger's projection, the
direct-attack challenger). -/
noncomputable def winAt (α : ℕ) : ℝ≥0∞ :=
  (ProbOracleComp.runWith (odir p impl (vkOf P α) (sc P α)) (progOf p A (vkOf P α)) {}).toOuterMeasure
    {x | x.2.won = true}

end Joint

theorem toOM_ne_top {β : Type} (μ : PMF β) (s : Set β) : μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (DLHash.toOM_le_one μ s)

theorem apply_ne_top {β : Type} (μ : PMF β) (b : β) : μ b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one b)

/-- **One run of the two-stage experiment is one run of the game** on `vk = g^α`. -/
theorem once_eq_winAt (hl : Laws P p ℓ t impl) (A : Machine 3) (α : ℕ) :
    Probability.Rewinding.once (firstAt P p impl A α) (fun _ => unifC ℓ) (ansAt P p ℓ impl α)
      (Split.okW winW) true = winAt P p impl A α := by
  have h := Split.prob_eq_once (T := Chal ℓ) (orec p impl (vkOf P α) (sc P α)) stopQ ansF updF winW
    (progOf p A (vkOf P α)) ({}, none)
    (fun q sr k hk => orec_stop hl _ _ q sr (inv_of_inr p impl _ _ _ q sr k hk).1
      (inv_of_inr p impl _ _ _ q sr k hk).2)
    (fun x hx => won_of_inl p impl _ _ _ x hx)
  unfold prob at h
  have hproj := runWith_orec_proj p impl (vkOf P α) (sc P α) (progOf p A (vkOf P α)) ({}, none)
  have e : (ProbOracleComp.runWith (orec p impl (vkOf P α) (sc P α)) (progOf p A (vkOf P α))
      ({}, none)).toOuterMeasure {x | winW x = true} = winAt P p impl A α := by
    rw [winAt, ← show ((({}, none) : RState).1) = ({} : ID.GameState) from rfl, ← hproj,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [← e]
  exact ((ENNReal.toReal_eq_toReal_iff' (toOM_ne_top _ _) (apply_ne_top _ _)).mp h).symm

/-- **The rewinding bound** (Lemma 19.2 applied as in the proof of Theorem 19.1): with
`ε_u = E_{α ←R Z_q} Pr[A wins on g^α]`, `ε_u² − ε_u / 2^ℓ ≤ E_α Pr[forkOut α = sc α]`. -/
theorem rewinding_bound (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hl : Laws P p ℓ t impl)
    (A : Machine 3) :
    (∑' α, uniformZ P.q α * winAt P p impl A α).toReal ^ 2 -
        (∑' α, uniformZ P.q α * winAt P p impl A α).toReal / 2 ^ ℓ ≤
      (∑' α, uniformZ P.q α * forkOut P p ℓ impl A α (some (sc P α))).toReal := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  have h := Probability.Rewinding.sq_sub_le_twice (firstJ P p impl A) (T := Chal ℓ)
    (ansJ P p ℓ impl) (okJ ℓ)
  have hcard : (Fintype.card (Chal ℓ) : ℝ) = 2 ^ ℓ := by simp
  rw [hcard] at h
  have e1 : Probability.Rewinding.once (firstJ P p impl A) (fun _ => unifC ℓ)
      (ansJ P p ℓ impl) (okJ ℓ) true = ∑' α, uniformZ P.q α * winAt P p impl A α := by
    rw [once_firstJ, PMF.bind_apply]
    exact tsum_congr fun α => by rw [once_eq_winAt hl]
  rw [e1] at h
  refine h.trans ?_
  have hfin : ∑' α, uniformZ P.q α * forkOut P p ℓ impl A α (some (sc P α)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun α =>
      mul_le_of_le_one_right' ((forkOut P p ℓ impl A α).coe_le_one _)).trans_eq (PMF.tsum_coe _))
  refine ENNReal.toReal_mono hfin ?_
  rw [twice_firstJ, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun α => ?_
  by_cases hα : α < P.q
  · gcongr; exact twice_le_forkOut hv hcq hl A hα
  · rw [uniformZ_apply hq, if_neg hα, zero_mul, zero_mul]

/-- **The real game** (`α` from the fair-coin sampler) is won with probability at most
`(1 + q/2^t) · ε_u`. -/
theorem prob_exp_le (hv : P.Valid) (hl : Laws P p ℓ t impl) (A : Machine 3) :
    prob (ID.exp p impl ID.Attack.direct A) (fun r => r.2.won = true) ≤
      (1 + (P.q : ℝ) / 2 ^ t) * (∑' α, uniformZ P.q α * winAt P p impl A α).toReal := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  have e : prob (ID.exp p impl ID.Attack.direct A) (fun r => r.2.won = true) =
      (∑' α, expSampler P.q t α * winAt P p impl A α).toReal := by
    unfold ID.exp
    rw [prob_bind_eq, hl.gen, tsum_map_mul]
    rfl
  rw [e]
  have hd := tsum_mul_le_of_dominated (expSampler_dominated hq t) (winAt P p impl A)
    (fun α => DLHash.toOM_le_one _ _)
  rw [ENNReal.ofReal_zero, add_zero] at hd
  have hfin : ∑' α, uniformZ P.q α * winAt P p impl A α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun α =>
      mul_le_of_le_one_right' (DLHash.toOM_le_one _ _)).trans_eq (PMF.tsum_coe _))
  have hc : (0 : ℝ) ≤ 1 + (P.q : ℝ) / 2 ^ t := by positivity
  calc (∑' α, expSampler P.q t α * winAt P p impl A α).toReal
      ≤ (ENNReal.ofReal (1 + (P.q : ℝ) / 2 ^ t) * ∑' α, uniformZ P.q α * winAt P p impl A α).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hd
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

end SchnorrID
end Foundations
