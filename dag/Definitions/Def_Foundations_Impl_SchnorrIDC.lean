import Definitions.Def_Foundations_SchnorrID_LawsVoid
import Definitions.Def_Foundations_Impl_SchnorrID_Rewind

/-!
# Schnorr's identification protocol with satisfiable laws (`LawsC`): rewinding

Boneh–Shoup (v0.6), Section 19.1 (Fig. 19.1, p. 756; Theorem 19.1, p. 757). The laws `Laws` of
`Def_Foundations_Impl_SchnorrID` are unsatisfiable (`Def_Foundations_SchnorrID_LawsVoid.not_laws`:
`V₁` would have to copy commitments of every length into its state). `LawsC` repairs them:

* `V₁(vk, u)` (for the honest verification keys `vk = vkOf α`) draws `c ←R {0,1}^ℓ` and stores
  `vst = vstOf (cutW P u) c`: the commitment if it has the length `w = ⌊log₂ p⌋ + 1` of a group
  element, otherwise the empty word (which no conversation accepts, `acc_cutW`);
* `V₂(vkOf α, vstOf (cutW P u) c, z)` accepts exactly when `Acc (g^α) u c z` (on its support);
* `G`, `P₁`, `P₂` as in `Laws`.

Every word a `LawsC` machine reads or writes in the honest protocol has a bounded length, so the
laws are satisfiable by fixed-clock machines (open node
`Foundations.SchnorrID.machines_existC`).

This file re-establishes the law-level analysis of `Def_Foundations_Impl_SchnorrID_Fork` and
`_Rewind` under `LawsC`. The only change in the experiment is the verifier state the challenger
stores at the impersonation attempt (`updFC`, instead of `updF`), hence the forked experiment
`forkOutC` (instead of `forkOut`). Proved: `correct_of_lawsC`, `orec_stopC`, `orec_postC`,
`acc_of_answerC`, `twice_le_forkOutC`, `once_eq_winAtC`, **`rewinding_boundC`** (Lemma 19.2 as in
the proof of Theorem 19.1: `ε_u² − ε_u / 2^ℓ ≤ E_α Pr[forkOutC α = sc α]`) and `prob_exp_leC`.
The proofs are those of the `Laws` versions with the cut commitment.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

variable (P : ZpParams)

/-- **The output laws of Schnorr's identification protocol, satisfiable version**: as `Laws`,
except that `V₁` stores the commitment cut to the length of a group element (`cutW`) and is
constrained only on the honest verification keys. -/
structure LawsC (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) : Prop where
  gen : ID.gen p impl = (expSampler P.q t).map fun a => (vkOf P a, sc P a)
  prove1 : ∀ a, a < P.q → ID.prove1 p impl (sc P a) =
    (expSampler P.q t).map fun b => (grp P (Schnorr.gen P ^ b).val, sc P b)
  verify1 : ∀ a u, ID.verify1 p impl (vkOf P a) u =
    (uniformWord ℓ).map fun c => (c, vstOf (cutW P u) c)
  prove2 : ∀ a b, a < P.q → b < P.q → ∀ c : List Bool, c.length = ℓ →
    ID.prove2 p impl (sc P a) (sc P b) c = PMF.pure (sc P ((b + a * cval c) % P.q))
  verify2 : ∀ (a : ℕ) (u c z : List Bool), c.length = ℓ →
    ∀ o ∈ (ID.verify2 p impl (vkOf P a) (vstOf (cutW P u) c) z).support,
      (o = encBit true ↔ Acc P (Schnorr.gen P ^ a).val u c z)

variable {P}

theorem length_grp_width (b : ℕ) : (grp P b).length = P.width := by simp [grp, bitsLE]

theorem cutW_grp (b : ℕ) : cutW P (grp P b) = grp P b := by
  simp [cutW, length_grp_width]

/-- **Correctness** (Definition 18.1, Fig. 19.1) under `LawsC`. -/
theorem correct_of_lawsC {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig} (hv : P.Valid)
    (hl : LawsC P p ℓ t impl) : ID.Correct p impl := by
  have := fact_p hv
  have hq := hv.2.1.pos
  intro k hk r hr
  rw [hl.gen, PMF.support_map] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  have haq := lt_of_mem_support_expSampler hq ha
  simp only [ID.honestRun, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
  obtain ⟨tp, htp, cv, hcv, z, hz, b, hb, rfl⟩ := hr
  rw [hl.prove1 a haq, PMF.support_map] at htp
  obtain ⟨β, hβ, rfl⟩ := htp
  have hβq := lt_of_mem_support_expSampler hq hβ
  rw [hl.verify1, PMF.support_map] at hcv
  obtain ⟨c, hc, rfl⟩ := hcv
  have hcl := mem_support_uniformWord hc
  rw [hl.prove2 a β haq hβq c hcl, PMF.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine ((hl.verify2 a _ c _ hcl b hb).mpr ?_)
  refine ⟨(β + a * cval c) % P.q, (Schnorr.gen P ^ β).val, Nat.mod_lt _ hq, ZMod.val_lt _,
    rfl, rfl, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, gen_pow_mod hv, pow_add, pow_mul]

/-! ### The challenger at the attempt (as in `Def_Foundations_Impl_SchnorrID_Fork`) -/

variable (P) in
/-- The challenger's state after the attempt with challenge `c`, under `LawsC`. -/
def updFC {ℓ : ℕ} (q : Q3) (sr : RState) (c : Chal ℓ) : RState :=
  (⟨sr.1.impersonating, sr.1.provers,
      sr.1.verifiers ++ [some (vstOf (cutW P q.2) (List.ofFn c), true)],
      sr.1.attempts + 1, sr.1.won⟩, sr.2)

/-- **At the attempt the challenger draws a uniform `c ∈ {0,1}^ℓ`**, answers `(j, c)` and stores
`vst = (u_t, c)`. -/
theorem orec_stopC {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : LawsC P p ℓ t impl) (α : ℕ) (sk : List Bool) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) :
    orec p impl (vkOf P α) sk q sr =
      (Probability.PMF.uniformOfFintype (Chal ℓ)).map fun c => (ansF q sr c, (updFC P) q sr c) := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨rfl, himp⟩ := hs
  have hm : ID.mayOpenVerifier ID.Attack.direct s = true := by
    simp only at h1 h3
    simp [ID.mayOpenVerifier, himp, ID.Attack.direct, h3, ID.GameState.attemptPending, h1]
  rw [orec, odir_one, hm, if_pos rfl, hl.verify1 α, uniformWord_eq, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  refine congrArg (fun f => PMF.map f (Probability.PMF.uniformOfFintype (Chal ℓ)))
    (funext fun c => ?_)
  simp only [Function.comp_apply, ansF, updFC, himp, if_true]
  have h12 : ¬ ((1 : Fin 3) = 2) := by decide
  simp [h12]

/-! ### After the stopping point -/

/-- After the attempt `(u_t, c)` was opened for `vk = g^α`: no other instance can be opened, the
only instance is the attempt, and a win records an accepting response. -/
def InvPostC (P : ZpParams) (α : ℕ) (u cw : List Bool) (sr : RState) : Prop :=
  sr.1.impersonating = true ∧ sr.1.attempts ≠ 0 ∧
    (∀ j e, sr.1.verifiers.getD j none = some e → e = (vstOf (cutW P u) cw, true)) ∧
    (sr.1.won = true → ∃ z, sr.2 = some z ∧ Acc P (Schnorr.gen P ^ α).val u cw z)

theorem orec_postC {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : LawsC P p ℓ t impl) (α : ℕ) (u cw : List Bool) (hcw : cw.length = ℓ) (q : Q3)
    (sr : RState) (h : InvPostC P α u cw sr) :
    ∀ x ∈ (orec p impl (vkOf P α) (sc P α) q sr).support, InvPostC P α u cw x.2 := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro x hx
  rw [orec, PMF.support_map] at hx
  obtain ⟨as, has, rfl⟩ := hx
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero, PMF.mem_support_pure_iff] at has
    subst has
    refine ⟨rfl, h2, h3, ?_⟩
    have h02 : ¬ ((0 : Fin 3) = 2) := by decide
    simpa [h02] using h4
  · have hm : ID.mayOpenVerifier ID.Attack.direct s = false := by
      simp only at h1 h2
      simp [ID.mayOpenVerifier, h1, ID.Attack.direct, h2]
    rw [odir_one, hm, if_neg (by simp), PMF.mem_support_pure_iff] at has
    subst has
    have h12 : ¬ ((1 : Fin 3) = 2) := by decide
    exact ⟨h1, h2, h3, by simpa [h12] using h4⟩
  · rw [odir_two] at has
    have hkeep : as = ([], s) → InvPostC P α u cw
        (as.1, (as.2, if (2 : Fin 3) = 2 ∧ as.2.won = true ∧ s.won = false then some (zOf w)
          else r)).2 := by
      rintro rfl
      refine ⟨h1, h2, h3, fun hw => ?_⟩
      simp only at hw
      simp only [hw, Bool.true_eq_false, and_false, if_false]
      exact h4 hw
    split at has
    · rename_i jw z hd
      split at has
      · rename_i j _
        split at has
        · rename_i vst isAtt he
          obtain ⟨rfl, rfl⟩ : vst = vstOf (cutW P u) cw ∧ isAtt = true := by
            have := h3 j _ he; simp only [Prod.mk.injEq] at this; exact this
          rw [PMF.support_map] at has
          obtain ⟨b, hb, rfl⟩ := has
          refine ⟨h1, h2, fun j' e he' => h3 j' e (getD_set_none _ _ _ _ he'), fun hw => ?_⟩
          simp only at hw ⊢
          by_cases hs : s.won = true
          · have hs' : ¬ (s.won = false) := by simp [hs]
            simp only [hs', and_false, if_false]
            exact h4 hs
          · have hs' : s.won = false := by simpa using hs
            rw [hs', Bool.false_or] at hw
            simp only [Bool.true_and, beq_iff_eq] at hw
            have hacc := (hl.verify2 α u cw z hcw b hb).mp hw
            have hz : zOf w = z := by rw [zOf, hd]
            refine ⟨z, ?_, hacc⟩
            simp [hs', hw, hz]
        · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
      · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
    · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)

/-- The state right after the attempt satisfies `InvPostC`. -/
theorem post_of_updC {P : ZpParams} {ℓ : ℕ} (α : ℕ) (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) (c : Chal ℓ) :
    InvPostC P α q.2 (List.ofFn c) ((updFC P) q sr c) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.2, by simp [updFC], fun j e he => ?_, fun hw => ?_⟩
  · simp only [updFC, h1, List.nil_append] at he
    rcases j with _ | j
    · simpa using he.symm
    · simp at he
  · simp [updFC, h2] at hw

/-- **Every winning continuation records an accepting response** for the stopping commitment
`u_t = q.2` and the challenge `c`. -/
theorem acc_of_answerC {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : LawsC P p ℓ t impl) (α : ℕ) (prog : Split.Prog Q3 (List Bool) (List Bool)) (q : Q3)
    (sr : RState) (k : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (hx : Sum.inr (q, sr, k) ∈
      (Split.splitRun (orec p impl (vkOf P α) (sc P α)) stopQ prog ({}, none)).support)
    (c : Chal ℓ) (x : List Bool × RState)
    (hxs : x ∈ (Split.answer (orec p impl (vkOf P α) (sc P α)) ansF (updFC P)
      (Sum.inr (q, sr, k)) c).support) (hw : winW x = true) :
    ∃ z, x.2.2 = some z ∧ Acc P (Schnorr.gen P ^ α).val q.2 (List.ofFn c) z := by
  obtain ⟨h0, hs⟩ := inv_of_inr p impl _ _ prog q sr k hx
  have hpost := Split.support_runWith_inv (orec p impl (vkOf P α) (sc P α))
    (InvPostC P α q.2 (List.ofFn c)) (orec_postC hl α q.2 (List.ofFn c) (by simp))
    (k (ansF q sr c)) ((updFC P) q sr c) (post_of_updC α q sr h0 hs c) x hxs
  exact hpost.2.2.2 hw


/-! ### The forked experiment under `LawsC` (as in `Def_Foundations_Impl_SchnorrID_Rewind`) -/

section ForkC

variable (P : ZpParams) (p : ID.Params) (ℓ : ℕ) (impl : Impl ID.sig) (A : Machine 3)

/-- The second stage: `A`'s continuation on the challenge `c`, with fresh coins. -/
noncomputable def ansAtC (α : ℕ) :
    Split.Outcome Q3 (List Bool) RState (List Bool) → Chal ℓ → PMF (List Bool × RState) :=
  Split.answer (orec p impl (vkOf P α) (sc P α)) ansF (updFC P)

/-- **The forked experiment** of the proof of Theorem 19.1 under `LawsC`. -/
noncomputable def forkOutC (α : ℕ) : PMF (Option (List Bool)) :=
  (firstAt P p impl A α).bind fun o => (unifC ℓ).bind fun c => (unifC ℓ).bind fun c' =>
    (ansAtC P p ℓ impl α o c).bind fun x => (ansAtC P p ℓ impl α o c').map fun x' =>
      forkResult P ℓ o c c' x x'

end ForkC

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- **A successful rewinding yields the discrete log.** -/
theorem twice_le_forkOutC (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hl : LawsC P p ℓ t impl)
    (A : Machine 3) {α : ℕ} (hα : α < P.q) :
    Probability.Rewinding.twice (firstAt P p impl A α) (fun _ => unifC ℓ) (ansAtC P p ℓ impl α)
        (Split.okW winW) true ≤ forkOutC P p ℓ impl A α (some (sc P α)) := by
  have hmap : Probability.Rewinding.twice (firstAt P p impl A α) (fun _ => unifC ℓ)
      (ansAtC P p ℓ impl α) (Split.okW winW) = (forkOutC P p ℓ impl A α).map Option.isSome := by
    rw [twice_eq, forkOutC]
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1; funext o; congr 1; funext c; congr 1; funext c'; congr 1; funext x
    congr 1; funext x'
    simp only [Function.comp_apply, forkResult]
    cases hb : (Split.okW winW o c x && Split.okW winW o c' x' && c != c') <;> simp
  rw [hmap, Split.map_apply_true, ← PMF.toOuterMeasure_apply_singleton]
  refine PMF.toOuterMeasure_mono _ fun r ⟨hr1, hr2⟩ => ?_
  simp only [Set.mem_ofPred_eq] at hr1
  simp only [Set.mem_singleton_iff]
  simp only [forkOutC, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr2
  obtain ⟨o, ho, c, -, c', -, x, hx, x', hx', rfl⟩ := hr2
  simp only [forkResult] at hr1 ⊢
  split_ifs at hr1 ⊢ with hok
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨h1, h2⟩, hne⟩ := hok
    rcases o with y | ⟨q, sr, k⟩
    · exact absurd h1 (by simp [Split.okW])
    · have hw : winW x = true := h1
      have hw' : winW x' = true := h2
      obtain ⟨z, hz, ha⟩ := acc_of_answerC hl α _ q sr k ho c x hx hw
      obtain ⟨z', hz', ha'⟩ := acc_of_answerC hl α _ q sr k ho c' x' hx' hw'
      rw [hz, hz', Option.getD_some, Option.getD_some]
      exact congrArg some (extWord_eq hv hα hcq (by simp) (by simp)
        (fun h => hne (List.ofFn_injective h)) ha ha')
  · simp at hr1

/-! ### The joint first stage `α ←R Z_q`, then `A` up to the attempt -/

section Joint

variable (P p ℓ impl) (A : Machine 3)

/-- The joint second stage. -/
noncomputable def ansJC (ao : ℕ × Split.Outcome Q3 (List Bool) RState (List Bool)) (c : Chal ℓ) :
    PMF (List Bool × RState) :=
  ansAtC P p ℓ impl ao.1 ao.2 c

theorem once_firstJC :
    Probability.Rewinding.once (firstJ P p impl A) (fun _ => unifC ℓ) (ansJC P p ℓ impl) (okJ ℓ) =
      (uniformZ P.q).bind fun α => Probability.Rewinding.once (firstAt P p impl A α)
        (fun _ => unifC ℓ) (ansAtC P p ℓ impl α) (Split.okW winW) := by
  simp only [Split.once_eq, firstJ, PMF.bind_bind, PMF.bind_map]
  rfl

theorem twice_firstJC :
    Probability.Rewinding.twice (firstJ P p impl A) (fun _ => unifC ℓ) (ansJC P p ℓ impl) (okJ ℓ) =
      (uniformZ P.q).bind fun α => Probability.Rewinding.twice (firstAt P p impl A α)
        (fun _ => unifC ℓ) (ansAtC P p ℓ impl α) (Split.okW winW) := by
  simp only [twice_eq, firstJ, PMF.bind_bind, PMF.bind_map]
  rfl

end Joint

/-- **One run of the two-stage experiment is one run of the game** on `vk = g^α`. -/
theorem once_eq_winAtC (hl : LawsC P p ℓ t impl) (A : Machine 3) (α : ℕ) :
    Probability.Rewinding.once (firstAt P p impl A α) (fun _ => unifC ℓ) (ansAtC P p ℓ impl α)
      (Split.okW winW) true = winAt P p impl A α := by
  have h := Split.prob_eq_once (T := Chal ℓ) (orec p impl (vkOf P α) (sc P α)) stopQ ansF (updFC P) winW
    (progOf p A (vkOf P α)) ({}, none)
    (fun q sr k hk => orec_stopC hl _ _ q sr (inv_of_inr p impl _ _ _ q sr k hk).1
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
`ε_u = E_{α ←R Z_q} Pr[A wins on g^α]`, `ε_u² − ε_u / 2^ℓ ≤ E_α Pr[forkOutC α = sc α]`. -/
theorem rewinding_boundC (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hl : LawsC P p ℓ t impl)
    (A : Machine 3) :
    (∑' α, uniformZ P.q α * winAt P p impl A α).toReal ^ 2 -
        (∑' α, uniformZ P.q α * winAt P p impl A α).toReal / 2 ^ ℓ ≤
      (∑' α, uniformZ P.q α * forkOutC P p ℓ impl A α (some (sc P α))).toReal := by
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  have h := Probability.Rewinding.sq_sub_le_twice (firstJ P p impl A) (T := Chal ℓ)
    (ansJC P p ℓ impl) (okJ ℓ)
  have hcard : (Fintype.card (Chal ℓ) : ℝ) = 2 ^ ℓ := by simp
  rw [hcard] at h
  have e1 : Probability.Rewinding.once (firstJ P p impl A) (fun _ => unifC ℓ)
      (ansJC P p ℓ impl) (okJ ℓ) true = ∑' α, uniformZ P.q α * winAt P p impl A α := by
    rw [once_firstJC, PMF.bind_apply]
    exact tsum_congr fun α => by rw [once_eq_winAtC hl]
  rw [e1] at h
  refine h.trans ?_
  have hfin : ∑' α, uniformZ P.q α * forkOutC P p ℓ impl A α (some (sc P α)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun α =>
      mul_le_of_le_one_right' ((forkOutC P p ℓ impl A α).coe_le_one _)).trans_eq (PMF.tsum_coe _))
  refine ENNReal.toReal_mono hfin ?_
  rw [twice_firstJC, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun α => ?_
  by_cases hα : α < P.q
  · gcongr; exact twice_le_forkOutC hv hcq hl A hα
  · rw [uniformZ_apply hq, if_neg hα, zero_mul, zero_mul]

/-- **The real game** (`α` from the fair-coin sampler) is won with probability at most
`(1 + q/2^t) · ε_u`. -/
theorem prob_exp_leC (hv : P.Valid) (hl : LawsC P p ℓ t impl) (A : Machine 3) :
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
