import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.Rewinding

/-!
# Splitting an oracle run at a stopping query (the law level of rewinding)

Support for Boneh–Shoup (v0.6), Lemma 19.2 (the rewinding lemma, p. 758) and the proof of
Theorem 19.1 (p. 759): to rewind an adversary `A` "to the point just after it sent `u_t`", the run
of `A` against a stateful challenger is cut at the first query satisfying a stopping test.

An adversary's run `A.runWith O x s` is `ProbOracleComp.runWith O (A.machine.runOracle A.time x) s`
(`Machine.runWith`), the interpretation of a free-monad program whose nodes are private fair
coins (`Sum.inl`) and external queries (`Sum.inr`). `splitRun O stop prog s` interprets `prog`
against `O` until the first external query `q` with `stop q s'` (in the current challenger state
`s'`), and returns, instead of answering it, the query, the state and the **continuation** of the
program (a function of the answer). The continuation is what rewinding re-runs: the adversary's
whole internal configuration at that point is in it.

* `runWith_eq_bind_split`: a run is the split followed by answering the stopping query once and
  resuming (`resume`).
* `support_split_inv`: a state invariant preserved by every non-stopping answer holds at the split
  point.
* `support_runWith_inv`: a state invariant preserved by every answer holds at the end of a run.
* `runWith_map_proj`: a challenger that keeps extra records (a state `σ'` projecting to `σ`) gives
  the same run on the projected state.
* `prob_eq_once`: if the stopping query is answered by a function of a uniform challenge
  `c ∈ T`, the probability of an event `W` of the run (false on runs that never stop) is
  `Rewinding.once` of the two-stage experiment (split; challenge; resume), so the rewinding lemma of
  cslib-frontier (`Cslib.Probability.Rewinding.sq_sub_le_twice`, Boneh–Shoup Lemma 19.2 with fresh
  second-stage coins) applies.
-/

namespace Foundations
namespace Split

open Cslib

variable {Q R σ α : Type}

/-- The programs of an adversary whose queries `Q` are answered by words of type `R`. -/
abbrev Prog (Q R α : Type) := ProbOracleComp (fun _ : Q => R) α

/-- The outcome of a split run: the run ended (`inl`, result and state) before any stopping query,
or it reached a stopping query (`inr`: the query, the challenger's state, the continuation). -/
abbrev Outcome (Q R σ α : Type) := (α × σ) ⊕ (Q × σ × (R → Prog Q R α))

/-- **Run until a stopping query**: answer coins and non-stopping queries, and return the first
query `q` with `stop q s` together with the state `s` and the continuation. -/
noncomputable def splitRun (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) :
    Prog Q R α → σ → PMF (Outcome Q R σ α)
  | .pure a, s => PMF.pure (.inl (a, s))
  | .liftBind (.inl n) k, s => (ProbComp.unifOracle n).bind fun i => splitRun O stop (k i) s
  | .liftBind (.inr q) k, s =>
    if stop q s then PMF.pure (.inr (q, s, k))
    else (O q s).bind fun rs => splitRun O stop (k rs.1) rs.2

/-- Answer the stopping query once and run the continuation to the end. -/
noncomputable def resume (O : Q → StateT σ PMF R) : Outcome Q R σ α → PMF (α × σ)
  | .inl x => PMF.pure x
  | .inr (q, s, k) => (O q s).bind fun rs => ProbOracleComp.runWith O (k rs.1) rs.2

theorem runWith_liftBind_inl (O : Q → StateT σ PMF R) (n : ℕ)
    (k : Fin (n + 1) → Prog Q R α) (s : σ) :
    ProbOracleComp.runWith O (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => R⟩)
      (.inl n) k) s =
      (ProbComp.unifOracle n).bind fun i => ProbOracleComp.runWith O (k i) s := by
  rw [PFunctor.FreeM.liftBind_eq]
  change ProbOracleComp.runWith O (OracleComp.query (spec := probOracleSpec fun _ : Q => R)
    (Sum.inl n) >>= k) s = _
  rw [ProbOracleComp.runWith_bind]
  unfold ProbOracleComp.runWith
  rw [OracleComp.runWith_query]
  change ((ProbComp.unifOracle n).bind fun a => PMF.pure (a, s)).bind _ = _
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind]

theorem runWith_liftBind_inr (O : Q → StateT σ PMF R) (q : Q)
    (k : R → Prog Q R α) (s : σ) :
    ProbOracleComp.runWith O (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => R⟩)
      (.inr q) k) s =
      (O q s).bind fun rs => ProbOracleComp.runWith O (k rs.1) rs.2 := by
  rw [PFunctor.FreeM.liftBind_eq]
  change ProbOracleComp.runWith O (ProbOracleComp.query (spec := fun _ : Q => R) q >>= k) s = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

/-- **A run is its split followed by one answer to the stopping query and the rest of the run.** -/
theorem runWith_eq_bind_split (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (s : σ) : ProbOracleComp.runWith O prog s = (splitRun O stop prog s).bind (resume O) := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    rw [ProbOracleComp.runWith_pure,
      show splitRun O stop (pure a) s = PMF.pure (.inl (a, s)) from rfl, PMF.pure_bind]
    rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl]
      simp only [splitRun, PMF.bind_bind]
      congr 1; funext i; exact ih i s
    · rw [runWith_liftBind_inr]
      simp only [splitRun]
      split_ifs
      · rw [PMF.pure_bind]; rfl
      · rw [PMF.bind_bind]; congr 1; funext rs; exact ih rs.1 rs.2

/-- **An invariant of the challenger's state preserved by every answer holds at the end.** -/
theorem support_runWith_inv (O : Q → StateT σ PMF R) (Inv : σ → Prop)
    (hO : ∀ q s, Inv s → ∀ x ∈ (O q s).support, Inv x.2) (prog : Prog Q R α) (s : σ)
    (hs : Inv s) : ∀ x ∈ (ProbOracleComp.runWith O prog s).support, Inv x.2 := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    intro x hx
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    rw [hx]; exact hs
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl]
      intro x hx
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨i, -, hx⟩ := hx
      exact ih i s hs x hx
    · rw [runWith_liftBind_inr]
      intro x hx
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨rs, hrs, hx⟩ := hx
      exact ih rs.1 rs.2 (hO q s hs rs hrs) x hx

/-- **An invariant preserved by every non-stopping answer holds where the run ends or stops.** -/
theorem support_split_inv (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (Inv : σ → Prop)
    (hO : ∀ q s, Inv s → stop q s = false → ∀ x ∈ (O q s).support, Inv x.2)
    (prog : Prog Q R α) (s : σ) (hs : Inv s) :
    ∀ o ∈ (splitRun O stop prog s).support,
      match o with
      | .inl x => Inv x.2
      | .inr (q, s', _) => Inv s' ∧ stop q s' = true := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    intro o ho
    rw [show splitRun O stop (pure a) s = PMF.pure (.inl (a, s)) from rfl,
      PMF.mem_support_pure_iff] at ho
    subst ho; exact hs
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · intro o ho
      simp only [splitRun, PMF.mem_support_bind_iff] at ho
      obtain ⟨i, -, ho⟩ := ho
      exact ih i s hs o ho
    · intro o ho
      simp only [splitRun] at ho
      split_ifs at ho with hst
      · rw [PMF.mem_support_pure_iff] at ho
        subst ho; exact ⟨hs, hst⟩
      · rw [PMF.mem_support_bind_iff] at ho
        obtain ⟨rs, hrs, ho⟩ := ho
        exact ih rs.1 rs.2 (hO q s hs (by simpa using hst) rs hrs) o ho

/-- **A recording challenger runs as the challenger it projects to.** -/
theorem runWith_map_proj {σ' : Type} (O : Q → StateT σ PMF R) (O' : Q → StateT σ' PMF R)
    (π : σ' → σ) (h : ∀ q s', (O' q s').map (Prod.map id π) = O q (π s')) (prog : Prog Q R α)
    (s' : σ') :
    (ProbOracleComp.runWith O' prog s').map (Prod.map id π) =
      ProbOracleComp.runWith O prog (π s') := by
  induction prog using PFunctor.FreeM.induction generalizing s' with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map]; rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl, runWith_liftBind_inl, PMF.map_bind]
      congr 1; funext i; exact ih i s'
    · rw [runWith_liftBind_inr, runWith_liftBind_inr, PMF.map_bind, ← h q s', PMF.bind_map]
      congr 1; funext rs; exact ih rs.1 rs.2

/-! ### The two-stage experiment of rewinding -/

section Rewind

variable {T : Type} [Fintype T] [Nonempty T]

/-- The second stage: from a stopping point, answer the query with the answer `ans q s c` and the
new state `upd q s c` of the challenge `c`, and run the continuation to the end. A run that never
stopped is returned unchanged. -/
noncomputable def answer (O : Q → StateT σ PMF R) (ans : Q → σ → T → R) (upd : Q → σ → T → σ) :
    Outcome Q R σ α → T → PMF (α × σ)
  | .inl x, _ => PMF.pure x
  | .inr (q, s, k), c => ProbOracleComp.runWith O (k (ans q s c)) (upd q s c)

/-- The test of the second stage: the run stopped and its end satisfies `W`. -/
def okW (W : α × σ → Bool) : Outcome Q R σ α → T → α × σ → Bool
  | .inl _, _, _ => false
  | .inr _, _, x => W x

theorem once_eq {S A : Type} (first : PMF S) (ch : S → PMF T) (ans : S → T → PMF A)
    (ok : S → T → A → Bool) :
    Probability.Rewinding.once first ch ans ok =
      first.bind fun s => (ch s).bind fun t => (ans s t).map (ok s t) := rfl

theorem map_apply_true {A : Type} (μ : PMF A) (f : A → Bool) :
    μ.map f true = μ.toOuterMeasure {x | f x = true} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- **The probability of an event of a run is the one-run success of the two-stage experiment**
when every stopping query (in a reachable state) is answered through a uniform challenge and the
event fails on every run that never stops. -/
theorem prob_eq_once (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (ans : Q → σ → T → R)
    (upd : Q → σ → T → σ) (W : α × σ → Bool) (prog : Prog Q R α) (s : σ)
    (hstop : ∀ q s' k, Sum.inr (q, s', k) ∈ (splitRun O stop prog s).support →
      O q s' = (Probability.PMF.uniformOfFintype T).map fun c => (ans q s' c, upd q s' c))
    (hend : ∀ x, Sum.inl x ∈ (splitRun O stop prog s).support → W x = false) :
    prob (ProbOracleComp.runWith O prog s) (fun x => W x = true) =
      (Probability.Rewinding.once (splitRun O stop prog s)
        (fun _ => Probability.PMF.uniformOfFintype T) (answer O ans upd) (okW W) true).toReal := by
  unfold prob
  congr 1
  rw [once_eq, runWith_eq_bind_split O stop prog s, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine tsum_congr fun o => ?_
  by_cases ho : o ∈ (splitRun O stop prog s).support
  swap
  · rw [PMF.mem_support_iff, not_not] at ho; simp [ho]
  congr 1
  rcases o with x | ⟨q, s', k⟩
  · have hw := hend x ho
    have hok : ∀ c : T, okW (Q := Q) (R := R) W (Sum.inl x) c x = false := fun _ => rfl
    rw [PMF.bind_apply]
    simp [resume, answer, PMF.toOuterMeasure_pure_apply, hw, hok]
  · rw [show resume O (.inr (q, s', k)) = (O q s').bind fun rs =>
        ProbOracleComp.runWith O (k rs.1) rs.2 from rfl, hstop q s' k ho, PMF.bind_map,
      PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine tsum_congr fun c => ?_
    congr 1
    rw [map_apply_true]
    rfl

end Rewind

end Split
end Foundations
