import Definitions.Def_Foundations_Impl_SchnorrIDC_EavL
import Definitions.Def_Foundations_InputSubmit
import Definitions.Def_Foundations_InlineForward

/-!
# Schnorr identification, eavesdropping: the oracle side of the simulator wrapper

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761): the direct impersonator `B` runs the eavesdropper `A`
and answers its transcript requests with `Sim(vk)`, forwarding the rest to its own challenger.
This file proves the oracle-level part of `Foundations.SchnorrID.sim_wrapperL` under `LawsC`; the
machine is `InlineFwd.fwdMachine` of `InSubmit.submit A` (`Def_Foundations_InputSubmit`: `A`
first hands its input `x = (params, vk)` to the handlers on a fifth channel).

## The joint oracle (`ojS`)

The handler state is `SimSt = Bool × List Bool` (the flag "impersonation begun" and the stored
input), encoded as `encSt (f, x) = f :: x`. For a host oracle `O'` (the direct challenger) and a
transcript law `tr`, channel by channel:

* `0` (transcript): `[]` if the flag is set, otherwise a draw of `tr x`;
* `1` (begin impersonation): set the flag, forward the empty word to the host's channel `0`;
* `2` (verifier open): forward the first `w + 1` bits of the query to the host's channel `1`;
* `3` (verifier finish): forward the query to the host's channel `2` if it has at most
  `kFin = |encodeTuple [unary 0, sc 0]|` bits, otherwise answer `[]` and do nothing;
* `4` (input): store the first `nIn + 1` bits of the query.

Forwarded answers are cut to `lAns` bits. The cuts make the handlers' clocks independent of the
query lengths (the inlining kit charges the worst case per query).

## Results

* `osim_le_omod` (**domination**): the eavesdropping challenger `osim` and its modification `omod`
  (long finish queries are no-ops) — every run of `A` wins against `osim` at most as often as
  against `omod`: under `LawsC`, a finish query longer than `kFin` never accepts, so it either
  changes nothing or closes the only attempt (a dead state, never won).
* `omod_eq_ojS` (**simulation**): against `ojS tr (odir …)` from `((false, x), {})` (with
  `tr x = simTr α`), `A`'s output and the host state are those against `omod` (`runWith_stateMap_inv`
  with the invariant "flag = impersonating, stored word = x, at most one verifier, of the form
  `vstOf (cutW u) c`").
* `win_le_ojS`: the chain, for the run of the eavesdropper on `x = (params, g^α)`.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

/-! ### Constants and the handler state -/

variable (P : ZpParams)

/-- The length of the eavesdropper's input `encodeTuple [params, vk]`. -/
def nIn (p : ID.Params) : ℕ := (encodeTuple [ID.paramsWord p, vkOf P 0]).length

/-- The longest meaningful verifier-finish query `encodeTuple [unary 0, sc a]`. -/
def kFin : ℕ := (encodeTuple [unary 0, sc P 0]).length

/-- The bound on the answers of the joint oracle. -/
def lAns (ℓ : ℕ) : ℕ := 2 * P.width + 2 * ℓ + 2 * (sc P 0).length + 4

/-- The handler state: the flag and the stored input. -/
abbrev SimSt := Bool × List Bool

/-- The encoding of the handler state. -/
def encSt (s : SimSt) : List Bool := s.1 :: s.2

variable {P}

theorem length_sc_eq (a : ℕ) : (sc P a).length = (sc P 0).length := by
  simp [sc, DLog.GroupDesc.encScalar, bitsLE]

theorem length_vkOf (α : ℕ) : (vkOf P α).length = P.width := length_grp_width _

theorem length_encodeTuple2 (a b : List Bool) :
    (encodeTuple [a, b]).length = 2 * a.length + 2 * b.length + 2 := by
  rw [Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_single, List.length_append,
    Tape.Prog.length_frame, Tape.Prog.length_frame]
  ring

theorem length_encodeTuple3 (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  rw [Tape.Prog.encodeTuple_cons, List.length_append, length_encodeTuple2,
    Tape.Prog.length_frame]
  ring

theorem nIn_eq (p : ID.Params) (α : ℕ) :
    (encodeTuple [ID.paramsWord p, vkOf P α]).length = nIn P p := by
  rw [nIn, length_encodeTuple2, length_encodeTuple2, length_vkOf, length_vkOf]

theorem nIn_val (p : ID.Params) : nIn P p = 4 * p.secBits + 2 * P.width + 4 := by
  rw [nIn, length_encodeTuple2, length_vkOf, ID.paramsWord, Tape.Prog.encodeTuple_single,
    Tape.Prog.length_frame]
  simp [unary]
  ring

/-! ### The joint oracle -/

variable (P) in
/-- **The joint oracle** of the simulator wrapper, for the host oracle `O'` and the transcript
law `tr`. -/
noncomputable def ojS {τ : Type} (p : ID.Params) (ℓ : ℕ) (tr : List Bool → PMF (List Bool))
    (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) :
    Fin 5 × List Bool → StateT (SimSt × τ) PMF (List Bool) := fun q st =>
  if q.1 = 0 then
    (if st.1.1 then PMF.pure ([], st) else (tr st.1.2).map fun w => (w, st))
  else if q.1 = 1 then
    (O' (0, []) st.2).map fun r => (r.1.take (lAns P ℓ), ((true, st.1.2), r.2))
  else if q.1 = 2 then
    (O' (1, q.2.take (P.width + 1)) st.2).map fun r => (r.1.take (lAns P ℓ), (st.1, r.2))
  else if q.1 = 3 then
    (if q.2.length ≤ kFin P then
      (O' (2, q.2) st.2).map fun r => (r.1.take (lAns P ℓ), (st.1, r.2))
    else PMF.pure ([], st))
  else PMF.pure ([], ((st.1.1, q.2.take (nIn P p + 1)), st.2))

/-- The eavesdropping challenger with simulated transcripts, where verifier-finish queries longer
than `kFin` change nothing. -/
noncomputable def omod (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (α : ℕ) :
    Q4 → StateT ID.GameState PMF (List Bool) := fun q s =>
  if q.1 = 3 ∧ kFin P < q.2.length then PMF.pure ([], s) else osim P p ℓ t impl α q s

/-! ### Generic run lemmas -/

section Generic

variable {Q σ₁ σ₂ α : Type}

/-- **Oracles related by a map of states on an invariant.** -/
theorem runWith_stateMap_inv (O₁ : Q → StateT σ₁ PMF (List Bool))
    (O₂ : Q → StateT σ₂ PMF (List Bool)) (f : σ₁ → σ₂) (I : σ₁ → Prop)
    (h : ∀ q s, I s → O₂ q (f s) = (O₁ q s).map fun r => (r.1, f r.2))
    (hI : ∀ q s, I s → ∀ r ∈ (O₁ q s).support, I r.2)
    (prog : Split.Prog Q (List Bool) α) :
    ∀ s, I s → ProbOracleComp.runWith O₂ prog (f s) =
      (ProbOracleComp.runWith O₁ prog s).map fun r => (r.1, f r.2) := by
  induction prog using PFunctor.FreeM.induction with
  | pure a =>
    intro s _
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | lift_bind a cont ih =>
    intro s hs
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [Split.runWith_liftBind_inl, Split.runWith_liftBind_inl, PMF.map_bind]
      congr 1; funext i; exact ih i s hs
    · rw [Split.runWith_liftBind_inr, Split.runWith_liftBind_inr, h q s hs, PMF.bind_map,
        PMF.map_bind]
      refine bind_congr_on_support _ fun r hr => ?_
      exact ih r.1 r.2 (hI q s hs r hr)

/-- The probability of an event at the end of a run. -/
noncomputable def endP (O : Q → StateT σ₁ PMF (List Bool)) (E : σ₁ → Prop)
    (prog : Split.Prog Q (List Bool) α) (s : σ₁) : ℝ≥0∞ :=
  (ProbOracleComp.runWith O prog s).toOuterMeasure {x | E x.2}

theorem endP_eq_one (O : Q → StateT σ₁ PMF (List Bool)) (E : σ₁ → Prop)
    (hE : ∀ q s, E s → ∀ r ∈ (O q s).support, E r.2) (prog : Split.Prog Q (List Bool) α) (s : σ₁)
    (hs : E s) : endP O E prog s = 1 := by
  rw [endP, PMF.toOuterMeasure_apply_eq_one_iff]
  intro x hx
  exact Split.support_runWith_inv O E hE prog s hs x hx

theorem endP_eq_zero (O : Q → StateT σ₁ PMF (List Bool)) (E D : σ₁ → Prop)
    (hD : ∀ q s, D s → ∀ r ∈ (O q s).support, D r.2) (hDE : ∀ s, D s → ¬ E s)
    (prog : Split.Prog Q (List Bool) α) (s : σ₁) (hs : D s) : endP O E prog s = 0 := by
  rw [endP, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro x hx hE
  exact hDE _ (Split.support_runWith_inv O D hD prog s hs x hx) hE

theorem tsum_mul_le_const {β : Type} (μ : PMF β) (g : β → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ b ∈ μ.support, g b ≤ c) : ∑' b, μ b * g b ≤ c := by
  calc ∑' b, μ b * g b ≤ ∑' b, μ b * c := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (h b hb) (zero_le)
        · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem endP_bind (O : Q → StateT σ₁ PMF (List Bool)) (E : σ₁ → Prop) (q : Q)
    (k : List Bool → Split.Prog Q (List Bool) α) (s : σ₁) :
    endP O E (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => List Bool⟩)
      (.inr q) k) s = ∑' r, O q s r * endP O E (k r.1) r.2 := by
  rw [endP, Split.runWith_liftBind_inr, PMF.toOuterMeasure_bind_apply]
  rfl

/-- **Domination of runs**: if the two oracles agree outside a set of queries `B`, and on a query
of `B` the second one answers `pure ([], s)` while every answer of the first one is `([], s)`, or
leads to a dead state (`D`: closed, never `E`), or starts from an `E`-state (closed under both),
the event `E` is at most as likely against the first oracle. -/
theorem endP_le (O₁ O₂ : Q → StateT σ₁ PMF (List Bool)) (E D I : σ₁ → Prop) (B : Q → Prop)
    (hagree : ∀ q s, I s → ¬ B q → O₁ q s = O₂ q s)
    (hB2 : ∀ q s, I s → B q → O₂ q s = PMF.pure ([], s))
    (hB1 : ∀ q s, I s → B q → ∀ r ∈ (O₁ q s).support, r = ([], s) ∨ D r.2 ∨ E s)
    (hI : ∀ q s, I s → ∀ r ∈ (O₁ q s).support, I r.2)
    (hD : ∀ q s, D s → ∀ r ∈ (O₁ q s).support, D r.2) (hDE : ∀ s, D s → ¬ E s)
    (hE₂ : ∀ q s, E s → ∀ r ∈ (O₂ q s).support, E r.2)
    (prog : Split.Prog Q (List Bool) α) :
    ∀ s, I s → endP O₁ E prog s ≤ endP O₂ E prog s := by
  induction prog using PFunctor.FreeM.induction with
  | pure a => intro s _; rfl
  | lift_bind a cont ih =>
    intro s hs
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · simp only [endP]
      rw [Split.runWith_liftBind_inl, Split.runWith_liftBind_inl, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_bind_apply]
      exact ENNReal.tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i s hs) (zero_le)
    · rw [endP_bind, endP_bind]
      by_cases hq : B q
      · rw [hB2 q s hs hq]
        have e : ∑' r, (PMF.pure (([] : List Bool), s)) r * endP O₂ E (cont r.1) r.2 =
            endP O₂ E (cont []) s := by
          rw [tsum_eq_single ([], s) (fun r hr => by rw [PMF.pure_apply, if_neg hr, zero_mul]),
            PMF.pure_apply, if_pos rfl, one_mul]
        rw [e]
        refine tsum_mul_le_const _ _ _ fun r hr => ?_
        rcases hB1 q s hs hq r hr with h | h | h
        · subst h; exact ih [] s hs
        · rw [endP_eq_zero O₁ E D hD hDE _ _ h]; exact zero_le
        · rw [endP_eq_one O₂ E hE₂ _ _ h]
          exact DLHash.toOM_le_one _ _
      · rw [hagree q s hs hq]
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (O₂ q s).support
        · exact mul_le_mul_of_nonneg_left (ih r.1 r.2 (hI q s hs r (by rwa [hagree q s hs hq])))
            (zero_le)
        · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]

end Generic

/-! ### The direct challenger under `LawsC` -/

section Laws

variable {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- **The eavesdropping challenger on the channels `1, 2, 3`** is the direct challenger. -/
theorem osim_succ (α : ℕ) (i : Fin 3) (w : List Bool) (s : ID.GameState) :
    osim P p ℓ t impl α (i.succ, w) s = odir p impl (vkOf P α) (sc P α) (i, w) s := by
  fin_cases i <;> rfl

theorem osim_zero (α : ℕ) (w : List Bool) (s : ID.GameState) :
    osim P p ℓ t impl α (0, w) s =
      if s.impersonating then PMF.pure ([], s) else (simTr P ℓ t α).map fun w => (w, s) := rfl

variable (P ℓ) in
/-- The invariant of the direct challenger's reachable states: at most one verifier instance, an
attempt with a stored state `vstOf (cutW u) c`, `|c| = ℓ`. -/
def HI (s : ID.GameState) : Prop :=
  s.verifiers.length ≤ s.attempts ∧ s.attempts ≤ 1 ∧
    ∀ j e, s.verifiers.getD j none = some e → ∃ u c : List Bool, c.length = ℓ ∧
      e = (vstOf (cutW P u) c, true)

/-- A dead state: nothing won, the only attempt closed. -/
def Dead (s : ID.GameState) : Prop :=
  s.won = false ∧ s.attempts ≠ 0 ∧ ∀ j, s.verifiers.getD j none = none

theorem HI_empty : HI P ℓ ({} : ID.GameState) := ⟨le_refl _, by simp, fun j e h => by simp at h⟩

theorem getD_set_none' {β : Type} (l : List (Option β)) (i j : ℕ) :
    (l.set i none).getD j none = if i = j then none else l.getD j none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2 h2 <;> simp_all

theorem mayOpen_direct (s : ID.GameState) :
    ID.mayOpenVerifier ID.Attack.direct s = true ↔
      s.impersonating = true ∧ s.attempts = 0 ∧ s.attemptPending = false := by
  unfold ID.mayOpenVerifier
  cases h : s.impersonating <;> simp [ID.Attack.direct]

theorem odir_zero_support (α : ℕ) (w : List Bool) (s : ID.GameState) (r : List Bool × ID.GameState)
    (hr : r ∈ (odir p impl (vkOf P α) (sc P α) (0, w) s).support) :
    r = ([], { s with impersonating := true }) := by
  rw [odir_zero, PMF.mem_support_pure_iff] at hr; exact hr

/-- The support of a verifier open. -/
theorem odir_one_support (hl : LawsC P p ℓ t impl) (α : ℕ) (w : List Bool) (s : ID.GameState)
    (r : List Bool × ID.GameState)
    (hr : r ∈ (odir p impl (vkOf P α) (sc P α) (1, w) s).support) :
    r = ([], s) ∨ (ID.mayOpenVerifier ID.Attack.direct s = true ∧ ∃ c : List Bool, c.length = ℓ ∧
      r = (encodeTuple [unary s.verifiers.length, c],
        { s with verifiers := s.verifiers ++ [some (vstOf (cutW P w) c, s.impersonating)],
                 attempts := if s.impersonating then s.attempts + 1 else s.attempts })) := by
  rw [odir_one] at hr
  by_cases hm : ID.mayOpenVerifier ID.Attack.direct s = true
  · rw [if_pos hm] at hr
    right
    rw [hl.verify1 α w, PMF.map_comp, PMF.support_map] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    exact ⟨hm, c, mem_support_uniformWord hc, rfl⟩
  · rw [if_neg hm] at hr
    left; rwa [PMF.mem_support_pure_iff] at hr

/-- The support of a verifier finish. -/
theorem odir_two_support (α : ℕ) (w : List Bool) (s : ID.GameState)
    (r : List Bool × ID.GameState)
    (hr : r ∈ (odir p impl (vkOf P α) (sc P α) (2, w) s).support) :
    r = ([], s) ∨ ∃ jw z j vst isAtt b, decodeArgs 2 w = some [jw, z] ∧ ID.decodeIndex jw = some j ∧
      s.verifiers.getD j none = some (vst, isAtt) ∧
      b ∈ (ID.verify2 p impl (vkOf P α) vst z).support ∧
      r = (encBit (b == encBit true),
        { s with verifiers := s.verifiers.set j none,
                 won := s.won || (isAtt && b == encBit true) }) := by
  rw [odir_two] at hr
  split at hr
  · rename_i jw z hd
    split at hr
    · rename_i j hj
      split at hr
      · rename_i vst isAtt he
        rw [PMF.support_map] at hr
        obtain ⟨b, hb, rfl⟩ := hr
        exact Or.inr ⟨jw, z, j, vst, isAtt, b, hd, hj, he, hb, rfl⟩
      · left; rwa [PMF.mem_support_pure_iff] at hr
    · left; rwa [PMF.mem_support_pure_iff] at hr
  · left; rwa [PMF.mem_support_pure_iff] at hr

end Laws

/-! ### Invariants of the direct challenger -/

section Inv

variable {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

theorem decodeArgs_spec {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hx
  · cases h; exact (Classical.choose_spec hx).2

theorem decodeIndex_spec {jw : List Bool} {j : ℕ} (h : ID.decodeIndex jw = some j) :
    jw = unary j := by
  unfold ID.decodeIndex at h
  split_ifs at h with hx
  · cases h; exact hx

theorem odir_HI (hl : LawsC P p ℓ t impl) (α : ℕ) (i : Fin 3) (w : List Bool) (s : ID.GameState)
    (hs : HI P ℓ s) : ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (i, w) s).support, HI P ℓ r.2 := by
  obtain ⟨h1, h2, h3⟩ := hs
  intro r hr
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero_support α w s r hr]; exact ⟨h1, h2, h3⟩
  · rcases odir_one_support hl α w s r hr with rfl | ⟨hm, c, hc, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · obtain ⟨hi, ha, -⟩ := (mayOpen_direct s).mp hm
      have hv : s.verifiers = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨?_, ?_, fun j e he => ?_⟩
      · simp [hv, hi, ha]
      · simp [hi, ha]
      · simp only [hv, List.nil_append, hi] at he
        rcases j with _ | j
        · simp only [List.getD_cons_zero, Option.some.injEq] at he
          exact ⟨w, c, hc, he.symm⟩
        · simp at he
  · rcases odir_two_support α w s r hr with rfl | ⟨jw, z, j, vst, isAtt, b, -, -, -, -, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · exact ⟨by simpa using h1, h2, fun j' e he => h3 j' e (getD_set_none _ _ _ _ he)⟩

theorem odir_dead (α : ℕ) (i : Fin 3) (w : List Bool) (s : ID.GameState) (hs : Dead s) :
    ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (i, w) s).support, Dead r.2 := by
  obtain ⟨h1, h2, h3⟩ := hs
  intro r hr
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero_support α w s r hr]; exact ⟨h1, h2, h3⟩
  · have hm : ¬ ID.mayOpenVerifier ID.Attack.direct s = true := fun hm =>
      h2 ((mayOpen_direct s).mp hm).2.1
    rw [odir_one, if_neg hm, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨h1, h2, h3⟩
  · rcases odir_two_support α w s r hr with rfl | ⟨jw, z, j, vst, isAtt, b, -, -, he, -, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · rw [h3 j] at he; cases he

theorem odir_won (α : ℕ) (i : Fin 3) (w : List Bool) (s : ID.GameState) (hs : s.won = true) :
    ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (i, w) s).support, r.2.won = true := by
  intro r hr
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero_support α w s r hr]; exact hs
  · rw [odir_one] at hr
    by_cases hm : ID.mayOpenVerifier ID.Attack.direct s = true
    · rw [if_pos hm, PMF.support_map] at hr
      obtain ⟨cv, -, rfl⟩ := hr
      exact hs
    · rw [if_neg hm, PMF.mem_support_pure_iff] at hr; subst hr; exact hs
  · rcases odir_two_support α w s r hr with rfl | ⟨jw, z, j, vst, isAtt, b, -, -, -, -, rfl⟩
    · exact hs
    · simp [hs]

theorem odir_imp (α : ℕ) (i : Fin 3) (hi : i ≠ 0) (w : List Bool) (s : ID.GameState) :
    ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (i, w) s).support,
      r.2.impersonating = s.impersonating := by
  intro r hr
  rcases fin3_cases i with rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [odir_one] at hr
    by_cases hm : ID.mayOpenVerifier ID.Attack.direct s = true
    · rw [if_pos hm, PMF.support_map] at hr
      obtain ⟨cv, -, rfl⟩ := hr
      rfl
    · rw [if_neg hm, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  · rcases odir_two_support α w s r hr with rfl | ⟨jw, z, j, vst, isAtt, b, -, -, -, -, rfl⟩
    · rfl
    · rfl

theorem odir_two_len (α : ℕ) (w : List Bool) (s : ID.GameState) :
    ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (2, w) s).support, r.1.length ≤ 1 := by
  intro r hr
  rcases odir_two_support α w s r hr with rfl | ⟨jw, z, j, vst, isAtt, b, -, -, -, -, rfl⟩
  · simp
  · simp [encBit]

/-- **A long verifier-finish query never accepts**: it changes nothing, or closes the only
attempt (a dead state), or the game was already won. -/
theorem odir_long (hl : LawsC P p ℓ t impl) (α : ℕ) (w : List Bool) (s : ID.GameState)
    (hs : HI P ℓ s) (hw : kFin P < w.length) :
    ∀ r ∈ (odir p impl (vkOf P α) (sc P α) (2, w) s).support,
      r = ([], s) ∨ Dead r.2 ∨ s.won = true := by
  obtain ⟨h1, h2, h3⟩ := hs
  intro r hr
  rcases odir_two_support α w s r hr with h | ⟨jw, z, j, vst, isAtt, b, hd, hj, he, hb, rfl⟩
  · exact Or.inl h
  · obtain ⟨u, c, hc, he'⟩ := h3 j _ he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    have hjl : j < s.verifiers.length := by
      by_contra hcon
      rw [List.getD_eq_default _ _ (by omega)] at he
      cases he
    have hj0 : j = 0 := by omega
    have hnacc : ¬ (b = encBit true) := by
      intro hbt
      have hacc := (hl.verify2 α u c z hc b hb).mp hbt
      obtain ⟨a, b', -, -, rfl, -, -⟩ := hacc
      have hw' : w = encodeTuple [jw, sc P a] := (decodeArgs_spec hd).symm
      have hjw : jw = unary 0 := by rw [decodeIndex_spec hj, hj0]
      rw [hw', hjw, length_encodeTuple2, length_sc_eq] at hw
      rw [kFin, length_encodeTuple2] at hw
      omega
    have hbF : (b == encBit true) = false := by simpa using hnacc
    by_cases hwon : s.won = true
    · exact Or.inr (Or.inr hwon)
    · right; left
      refine ⟨?_, by simp only; omega, fun j' => ?_⟩
      · simp only [hbF, Bool.and_false, Bool.or_false]; simpa using hwon
      · simp only
        rw [getD_set_none', hj0]
        split_ifs with h
        · rfl
        · exact List.getD_eq_default _ _ (by omega)

theorem cutW_take (u : List Bool) : cutW P (u.take (P.width + 1)) = cutW P u := by
  unfold cutW
  by_cases h : u.length = P.width
  · rw [List.take_of_length_le (by omega)]
  · rw [if_neg h, if_neg]
    rw [List.length_take]
    omega

theorem map_take_eq {σ : Type} (μ : PMF (List Bool × σ)) (L : ℕ)
    (h : ∀ r ∈ μ.support, r.1.length ≤ L) : μ.map (fun r => (r.1.take L, r.2)) = μ := by
  rw [← PMF.bind_pure_comp]
  conv_rhs => rw [← PMF.bind_pure μ]
  refine bind_congr_on_support _ fun r hr => ?_
  simp [List.take_of_length_le (h r hr)]

/-- **A verifier open with the commitment cut to `w + 1` bits** is the same draw, the answer cut
to `lAns` bits. -/
theorem odir_one_take (hl : LawsC P p ℓ t impl) (α : ℕ) (w : List Bool) (s : ID.GameState)
    (hs : HI P ℓ s) :
    odir p impl (vkOf P α) (sc P α) (1, w) s =
      (odir p impl (vkOf P α) (sc P α) (1, w.take (P.width + 1)) s).map
        fun r => (r.1.take (lAns P ℓ), r.2) := by
  rw [odir_one, odir_one]
  by_cases hm : ID.mayOpenVerifier ID.Attack.direct s = true
  · rw [if_pos hm, if_pos hm, hl.verify1 α w, hl.verify1 α _, PMF.map_comp, PMF.map_comp,
      PMF.map_comp, cutW_take]
    obtain ⟨-, ha, -⟩ := (mayOpen_direct s).mp hm
    have hv : s.verifiers.length = 0 := by have := hs.1; omega
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine bind_congr_on_support _ fun c hc => ?_
    have hcl := mem_support_uniformWord hc
    simp only [Function.comp_apply]
    congr 2
    refine (List.take_of_length_le ?_).symm
    rw [length_encodeTuple2, hv, hcl, lAns]
    simp [unary]
    omega
  · rw [if_neg hm, if_neg hm, PMF.pure_map]
    simp

end Inv

/-! ### Domination and simulation -/

section Main

variable {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

theorem q4_cases (i : Fin 4) : i = 0 ∨ i = (0 : Fin 3).succ ∨ i = (1 : Fin 3).succ ∨
    i = (2 : Fin 3).succ := by
  fin_cases i <;> simp <;> rfl

theorem osim_HI (hl : LawsC P p ℓ t impl) (α : ℕ) (q : Q4) (s : ID.GameState) (hs : HI P ℓ s) :
    ∀ r ∈ (osim P p ℓ t impl α q s).support, HI P ℓ r.2 := by
  obtain ⟨i, w⟩ := q
  intro r hr
  rcases q4_cases i with rfl | rfl | rfl | rfl
  · rw [osim_zero] at hr
    split_ifs at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs
    · rw [PMF.support_map] at hr; obtain ⟨w', -, rfl⟩ := hr; exact hs
  all_goals rw [osim_succ] at hr; exact odir_HI hl α _ w s hs r hr

theorem osim_dead (α : ℕ) (q : Q4) (s : ID.GameState) (hs : Dead s) :
    ∀ r ∈ (osim P p ℓ t impl α q s).support, Dead r.2 := by
  obtain ⟨i, w⟩ := q
  intro r hr
  rcases q4_cases i with rfl | rfl | rfl | rfl
  · rw [osim_zero] at hr
    split_ifs at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs
    · rw [PMF.support_map] at hr; obtain ⟨w', -, rfl⟩ := hr; exact hs
  all_goals rw [osim_succ] at hr; exact odir_dead α _ w s hs r hr

theorem osim_won (α : ℕ) (q : Q4) (s : ID.GameState) (hs : s.won = true) :
    ∀ r ∈ (osim P p ℓ t impl α q s).support, r.2.won = true := by
  obtain ⟨i, w⟩ := q
  intro r hr
  rcases q4_cases i with rfl | rfl | rfl | rfl
  · rw [osim_zero] at hr
    split_ifs at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs
    · rw [PMF.support_map] at hr; obtain ⟨w', -, rfl⟩ := hr; exact hs
  all_goals rw [osim_succ] at hr; exact odir_won α _ w s hs r hr

/-- **Domination**: every run wins against `osim` at most as often as against `omod`. -/
theorem osim_le_omod (hl : LawsC P p ℓ t impl) (α : ℕ) {β : Type}
    (prog : Split.Prog Q4 (List Bool) β) (s : ID.GameState) (hs : HI P ℓ s) :
    endP (osim P p ℓ t impl α) (fun s => s.won = true) prog s ≤
      endP (omod P p ℓ t impl α) (fun s => s.won = true) prog s := by
  refine endP_le _ _ _ Dead (HI P ℓ) (fun q => q.1 = 3 ∧ kFin P < q.2.length)
    (fun q s _ hq => ?_) (fun q s _ hq => ?_) (fun q s hs hq => ?_) (fun q s hs => osim_HI hl α q s hs)
    (fun q s hs => osim_dead α q s hs) (fun s hs hw => by rw [hs.1] at hw; cases hw)
    (fun q s hs => ?_) prog s hs
  · simp only [omod]; rw [if_neg hq]
  · simp only [omod]; rw [if_pos hq]
  · obtain ⟨i, w⟩ := q
    obtain ⟨h3, hlen⟩ := hq
    simp only at h3 hlen
    subst h3
    intro r hr
    rw [show ((3 : Fin 4), w) = ((2 : Fin 3).succ, w) from rfl, osim_succ] at hr
    exact odir_long hl α w s hs hlen r hr
  · intro r hr
    simp only [omod] at hr
    split_ifs at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact hs
    · exact osim_won α q s hs r hr

variable (P p ℓ impl) in
/-- The joint oracle seen by the eavesdropper (its four channels). -/
noncomputable def ojR (tr : List Bool → PMF (List Bool)) (α : ℕ) :
    Q4 → StateT (SimSt × ID.GameState) PMF (List Bool) := fun q =>
  ojS P p ℓ tr (odir p impl (vkOf P α) (sc P α)) (q.1.castSucc, q.2)

/-- The invariant of the simulation. -/
def IS (P : ZpParams) (ℓ : ℕ) (x : List Bool) (st : SimSt × ID.GameState) : Prop :=
  st.1.1 = st.2.impersonating ∧ st.1.2 = x ∧ HI P ℓ st.2

theorem ojR_zero (tr : List Bool → PMF (List Bool)) (α : ℕ) (w : List Bool)
    (st : SimSt × ID.GameState) :
    ojR P p ℓ impl tr α (0, w) st =
      if st.1.1 then PMF.pure ([], st) else (tr st.1.2).map fun w => (w, st) := rfl

theorem ojR_one (tr : List Bool → PMF (List Bool)) (α : ℕ) (w : List Bool)
    (st : SimSt × ID.GameState) :
    ojR P p ℓ impl tr α ((0 : Fin 3).succ, w) st =
      (odir p impl (vkOf P α) (sc P α) (0, []) st.2).map
        fun r => (r.1.take (lAns P ℓ), ((true, st.1.2), r.2)) := rfl

theorem ojR_two (tr : List Bool → PMF (List Bool)) (α : ℕ) (w : List Bool)
    (st : SimSt × ID.GameState) :
    ojR P p ℓ impl tr α ((1 : Fin 3).succ, w) st =
      (odir p impl (vkOf P α) (sc P α) (1, w.take (P.width + 1)) st.2).map
        fun r => (r.1.take (lAns P ℓ), (st.1, r.2)) := rfl

theorem ojR_three (tr : List Bool → PMF (List Bool)) (α : ℕ) (w : List Bool)
    (st : SimSt × ID.GameState) :
    ojR P p ℓ impl tr α ((2 : Fin 3).succ, w) st =
      if w.length ≤ kFin P then
        (odir p impl (vkOf P α) (sc P α) (2, w) st.2).map
          fun r => (r.1.take (lAns P ℓ), (st.1, r.2))
      else PMF.pure ([], st) := rfl

theorem omod_succ (α : ℕ) (i : Fin 3) (w : List Bool) (s : ID.GameState) :
    omod P p ℓ t impl α (i.succ, w) s =
      if i = 2 ∧ kFin P < w.length then PMF.pure ([], s)
      else odir p impl (vkOf P α) (sc P α) (i, w) s := by
  simp only [omod]
  rw [osim_succ]
  congr 1
  fin_cases i <;> simp

/-- **Simulation**: against the joint oracle from a state with the invariant, the eavesdropper's
output and the host state are those against `omod`. -/
theorem omod_eq_ojR (hl : LawsC P p ℓ t impl) (α : ℕ) (tr : List Bool → PMF (List Bool))
    (x : List Bool) (htr : tr x = simTr P ℓ t α) {β : Type} (prog : Split.Prog Q4 (List Bool) β)
    (st : SimSt × ID.GameState) (hst : IS P ℓ x st) :
    ProbOracleComp.runWith (omod P p ℓ t impl α) prog st.2 =
      (ProbOracleComp.runWith (ojR P p ℓ impl tr α) prog st).map fun r => (r.1, r.2.2) := by
  refine runWith_stateMap_inv (ojR P p ℓ impl tr α) (omod P p ℓ t impl α) Prod.snd (IS P ℓ x)
    (fun q st hst => ?_) (fun q st hst => ?_) prog st hst
  · obtain ⟨i, w⟩ := q
    obtain ⟨⟨f, x'⟩, s⟩ := st
    obtain ⟨hf, hx, hs⟩ := hst
    simp only at hf hx
    subst hf hx
    rcases q4_cases i with rfl | rfl | rfl | rfl
    · rw [ojR_zero]
      simp only [omod, show ¬ ((0 : Fin 4) = 3 ∧ kFin P < w.length) by simp]
      rw [if_false, osim_zero]
      cases s.impersonating
      · simp only [Bool.false_eq_true, if_false, PMF.map_comp, htr]; rfl
      · simp
    · rw [ojR_one, omod_succ, if_neg (by simp), odir_zero, odir_zero, PMF.pure_map, PMF.pure_map]
      simp
    · rw [ojR_two, omod_succ, if_neg (by simp), odir_one_take hl α w s hs, PMF.map_comp]
      rfl
    · rw [ojR_three, omod_succ]
      by_cases hw : w.length ≤ kFin P
      · rw [if_neg (by omega), if_pos hw, PMF.map_comp]
        exact (map_take_eq _ _ fun r hr => (odir_two_len α w s r hr).trans
          (by simp [lAns])).symm
      · rw [if_pos ⟨rfl, by omega⟩, if_neg hw, PMF.pure_map]
  · obtain ⟨i, w⟩ := q
    obtain ⟨⟨f, x'⟩, s⟩ := st
    obtain ⟨hf, hx, hs⟩ := hst
    simp only at hf hx
    intro r hr
    rcases q4_cases i with rfl | rfl | rfl | rfl
    · rw [ojR_zero] at hr
      split_ifs at hr
      · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hf, hx, hs⟩
      · rw [PMF.support_map] at hr; obtain ⟨w', -, rfl⟩ := hr; exact ⟨hf, hx, hs⟩
    · rw [ojR_one, PMF.support_map] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      have e := odir_zero_support (p := p) (impl := impl) α [] s r' hr'
      refine ⟨by rw [e], hx, ?_⟩
      exact odir_HI hl α 0 [] s hs r' hr'
    · rw [ojR_two, PMF.support_map] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      refine ⟨?_, hx, odir_HI hl α 1 _ s hs r' hr'⟩
      rw [odir_imp α 1 (by decide) _ s r' hr']; exact hf
    · rw [ojR_three] at hr
      split_ifs at hr
      · rw [PMF.support_map] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        refine ⟨?_, hx, odir_HI hl α 2 _ s hs r' hr'⟩
        rw [odir_imp α 2 (by decide) _ s r' hr']; exact hf
      · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hf, hx, hs⟩

/-- **The oracle part of the simulator wrapper**: the eavesdropper wins against `osim` at most as
often as the host game is won when it runs against the joint oracle from `((false, x), {})`. -/
theorem win_le_ojR (hl : LawsC P p ℓ t impl) (α : ℕ) (tr : List Bool → PMF (List Bool))
    (x : List Bool) (htr : tr x = simTr P ℓ t α) {β : Type} (prog : Split.Prog Q4 (List Bool) β) :
    (ProbOracleComp.runWith (osim P p ℓ t impl α) prog {}).toOuterMeasure {x | x.2.won = true} ≤
      ((ProbOracleComp.runWith (ojR P p ℓ impl tr α) prog ((false, x), {})).map
        fun r => (r.1, r.2.2)).toOuterMeasure {x | x.2.won = true} := by
  have h1 := osim_le_omod (P := P) (p := p) (t := t) hl α prog {} HI_empty
  have h2 := omod_eq_ojR hl α tr x htr prog ((false, x), {}) ⟨rfl, rfl, HI_empty⟩
  simp only [endP] at h1
  rw [h2] at h1
  exact h1

end Main

/-! ### The joint oracle keeps the handler invariant -/

section Joint

variable {p : ID.Params} {ℓ : ℕ}

theorem ojS_four {τ : Type} (tr : List Bool → PMF (List Bool))
    (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (b : List Bool) (st : SimSt × τ) :
    ojS P p ℓ tr O' (Fin.last 4, b) st =
      PMF.pure ([], ((st.1.1, b.take (nIn P p + 1)), st.2)) := rfl

/-- **The joint oracle keeps the stored word short and answers with at most `lAns` bits.** -/
theorem ojS_inv {τ : Type} (tr : List Bool → PMF (List Bool))
    (htrL : ∀ x, ∀ w ∈ (tr x).support, w.length ≤ lAns P ℓ)
    (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5) (b : List Bool) (s : SimSt)
    (u : τ) (hs : s.2.length ≤ nIn P p + 1) :
    ∀ r ∈ (ojS P p ℓ tr O' (o, b) (s, u)).support,
      r.2.1.2.length ≤ nIn P p + 1 ∧ r.1.length ≤ lAns P ℓ := by
  intro r hr
  unfold ojS at hr
  split_ifs at hr
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩
  · rw [PMF.support_map] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    exact ⟨hs, htrL _ w hw⟩
  · rw [PMF.support_map] at hr
    obtain ⟨r', -, rfl⟩ := hr
    exact ⟨hs, by simp⟩
  · rw [PMF.support_map] at hr
    obtain ⟨r', -, rfl⟩ := hr
    exact ⟨hs, by simp⟩
  · rw [PMF.support_map] at hr
    obtain ⟨r', -, rfl⟩ := hr
    exact ⟨hs, by simp⟩
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨by simp, by simp⟩

end Joint

end SchnorrID
end Foundations
