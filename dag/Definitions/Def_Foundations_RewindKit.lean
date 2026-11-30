import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-!
# A generic rewinding kit for oracle programs: coin logging and replay

Support for Boneh–Shoup (v0.6), Lemma 19.2 (the rewinding lemma, p. 758) and the proof of
Theorem 19.1 (p. 759). The law-level rewinding of `Def_Foundations_Impl_SchnorrID_Split` re-runs
the **continuation** of an adversary at a stopping query. No machine can copy a continuation;
a machine rewinds by **re-running the adversary from the start with the same coins**. This file
proves that the two coincide, for any program and any challenger that answers deterministically
before the stopping query.

An adversary's run is `ProbOracleComp.runWith O prog s` for the program `prog : Split.Prog Q R α`
(coin nodes `Sum.inl n` drawing `i ∈ Fin (n + 1)`, query nodes `Sum.inr q`). A coin value is logged
as the natural number `i.val`.

* `splitLog O stop prog s`: `Split.splitRun` that also returns the list of coins drawn before the
  stopping query (`splitLog_map_fst`: its first component is `splitRun`).
* `runLog O stop prog s` (**pass 1**): a whole run that logs its coins up to the first stopping query
  and stops logging there (`runLog_eq`: the split, then `Split.resume`, with the log).
* `runFrom O prog L s` (**pass 2**): a whole run whose coin nodes take the logged coins of `L`
  first (the value `m` at a node of range `n + 1` is read as `m mod (n + 1)`), then fresh coins
  (`runFrom_nil`: with no log it is the run).
* **`runFrom_eq_resume`** (replay): if the challenger answers every non-stopping query by a point
  mass in the states of an invariant it preserves, then for every split outcome `o` with its log
  `L`, re-running from the start on `L` is `resume O o`: the replay reaches the same stopping
  query in the same state with the same continuation.
* `twoPass O stop prog s` (log, then replay from the same initial state) and **`twoPass_eq`**:
  `twoPass = splitRun.bind fun o => (resume o).bind fun x => (resume o).map (x, ·)` — two
  independent continuations of one split, which is the rewinding experiment
  (`twoPass_eq_answer`: with the stopping query answered through a uniform challenge, the two
  continuations run on independent challenges `c, c'`).
* `recO`, `stopR`: a challenger that also records the answer to the first stopping query (where a
  rewinding reduction reads its challenge), with `splitRun_recO`, `runWith_recO_some` and
  `twoPass_recO`: the two-pass experiment of the recording challenger, in terms of the original one.
* `coinQ dec prog`: **coins as queries** (coin node `n` becomes a query `Sum.inl n` on an extra
  channel, decoded by `dec`); `runWith_coinQ`: against a host that answers such queries with fresh
  uniform words that decode to a uniform coin (`coinHost`), it runs as `prog`.

The kit is exact (equalities of laws); no efficiency is involved. The machine realizing
`twoPass` keeps its coin log on a work tape (constant overhead per step), see
`Def_Foundations_SchnorrID_TwoPass`.
-/

namespace Foundations
namespace RewindKit

open Cslib Split

variable {Q R σ α : Type}

/-! ### Logging the coins of a split run -/

/-- `Split.splitRun`, also returning the coins drawn (as `i.val`) before the stopping query. -/
noncomputable def splitLog (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) :
    Prog Q R α → σ → PMF (Outcome Q R σ α × List ℕ)
  | .pure a, s => PMF.pure (.inl (a, s), [])
  | .liftBind (.inl n) k, s => (ProbComp.unifOracle n).bind fun i =>
      (splitLog O stop (k i) s).map fun oL => (oL.1, i.val :: oL.2)
  | .liftBind (.inr q) k, s =>
    if stop q s then PMF.pure (.inr (q, s, k), [])
    else (O q s).bind fun rs => splitLog O stop (k rs.1) rs.2

theorem splitLog_map_fst (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (s : σ) : (splitLog O stop prog s).map Prod.fst = splitRun O stop prog s := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a => rw [show splitLog O stop (pure a) s = PMF.pure (.inl (a, s), []) from rfl,
      PMF.pure_map]; rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · simp only [splitLog, splitRun, PMF.map_bind, PMF.map_comp]
      congr 1; funext i; exact ih i s
    · simp only [splitLog, splitRun]
      split_ifs
      · rw [PMF.pure_map]
      · rw [PMF.map_bind]; congr 1; funext rs; exact ih rs.1 rs.2

/-- **Pass 1**: a whole run logging its coins until the first stopping query. -/
noncomputable def runLog (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) :
    Prog Q R α → σ → PMF ((α × σ) × List ℕ)
  | .pure a, s => PMF.pure ((a, s), [])
  | .liftBind (.inl n) k, s => (ProbComp.unifOracle n).bind fun i =>
      (runLog O stop (k i) s).map fun xL => (xL.1, i.val :: xL.2)
  | .liftBind (.inr q) k, s =>
    if stop q s then
      ((O q s).bind fun rs => ProbOracleComp.runWith O (k rs.1) rs.2).map fun x => (x, [])
    else (O q s).bind fun rs => runLog O stop (k rs.1) rs.2

/-- Pass 1 is the split, then one answer to the stopping query and the rest of the run. -/
theorem runLog_eq (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α) (s : σ) :
    runLog O stop prog s =
      (splitLog O stop prog s).bind fun oL => (resume O oL.1).map fun x => (x, oL.2) := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    rw [show runLog O stop (pure a) s = PMF.pure ((a, s), []) from rfl,
      show splitLog O stop (pure a) s = PMF.pure (.inl (a, s), []) from rfl, PMF.pure_bind]
    simp [resume]
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · simp only [runLog, splitLog, PMF.bind_bind, PMF.bind_map]
      congr 1; funext i
      rw [ih i s, PMF.map_bind]
      congr 1; funext oL
      simp only [Function.comp_apply, PMF.map_comp]
      rfl
    · simp only [runLog, splitLog]
      split_ifs
      · rw [PMF.pure_bind]; rfl
      · rw [PMF.bind_bind]; congr 1; funext rs; exact ih rs.1 rs.2

/-! ### Replaying the logged coins -/

/-- **Pass 2**: a whole run whose coin nodes take the logged coins of the list first (a logged `m`
at a node of range `n + 1` is `m mod (n + 1)`), then fresh coins. -/
noncomputable def runFrom (O : Q → StateT σ PMF R) : Prog Q R α → List ℕ → σ → PMF (α × σ)
  | .pure a, _, s => PMF.pure (a, s)
  | .liftBind (.inl n) k, [], s => (ProbComp.unifOracle n).bind fun i => runFrom O (k i) [] s
  | .liftBind (.inl n) k, m :: L, s =>
      runFrom O (k ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) L s
  | .liftBind (.inr q) k, L, s => (O q s).bind fun rs => runFrom O (k rs.1) L rs.2

/-- With no log, pass 2 is the run. -/
theorem runFrom_nil (O : Q → StateT σ PMF R) (prog : Prog Q R α) (s : σ) :
    runFrom O prog [] s = ProbOracleComp.runWith O prog s := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a => rw [ProbOracleComp.runWith_pure]; rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl]
      simp only [runFrom]
      congr 1; funext i; exact ih i s
    · rw [runWith_liftBind_inr]
      simp only [runFrom]
      congr 1; funext rs; exact ih rs.1 rs.2

/-- **Replay.** If the challenger answers every non-stopping query by a point mass in the states
of an invariant it preserves, re-running the program from its initial state on the coins logged
by a split reaches the same stopping point: it is `resume O` of the split outcome. -/
theorem runFrom_eq_resume (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (Inv : σ → Prop)
    (hInv : ∀ q s, Inv s → stop q s = false → ∀ x ∈ (O q s).support, Inv x.2)
    (hdet : ∀ q s, Inv s → stop q s = false → ∃ r, O q s = PMF.pure r)
    (prog : Prog Q R α) (s : σ) (hs : Inv s) :
    ∀ oL ∈ (splitLog O stop prog s).support, runFrom O prog oL.2 s = resume O oL.1 := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    intro oL hoL
    rw [show splitLog O stop (pure a) s = PMF.pure (.inl (a, s), []) from rfl,
      PMF.mem_support_pure_iff] at hoL
    subst hoL; rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · intro oL hoL
      simp only [splitLog, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hoL
      obtain ⟨i, -, oL', hoL', rfl⟩ := hoL
      simp only [runFrom]
      have hi : (⟨i.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hi]
      exact ih i s hs oL' hoL'
    · intro oL hoL
      simp only [splitLog] at hoL
      split_ifs at hoL with hst
      · rw [PMF.mem_support_pure_iff] at hoL
        subst hoL
        simp only [runFrom, resume]
        congr 1; funext rs; exact runFrom_nil O _ _
      · have hst' : stop q s = false := by simpa using hst
        obtain ⟨r, hr⟩ := hdet q s hs hst'
        rw [hr, PMF.pure_bind] at hoL
        have hr' : Inv r.2 := hInv q s hs hst' r (by rw [hr]; simp)
        simp only [runFrom]
        rw [hr, PMF.pure_bind]
        exact ih r.1 r.2 hr' oL hoL

/-! ### The two-pass experiment -/

/-- **The two-pass experiment**: pass 1 logs the coins up to the stopping query and runs to the
end; pass 2 restarts from the same initial state on the logged coins, then fresh ones. -/
noncomputable def twoPass (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (s : σ) : PMF ((α × σ) × (α × σ)) :=
  (runLog O stop prog s).bind fun xL => (runFrom O prog xL.2 s).map fun x' => (xL.1, x')

theorem bind_congr_support {β γ : Type} (μ : PMF β) {f g : β → PMF γ}
    (h : ∀ b ∈ μ.support, f b = g b) : μ.bind f = μ.bind g := by
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ μ.support
  · rw [h b hb]
  · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]

/-- **The two passes are two independent continuations of one split** (the rewinding experiment),
when the challenger is deterministic before the stopping query. -/
theorem twoPass_eq (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (Inv : σ → Prop)
    (hInv : ∀ q s, Inv s → stop q s = false → ∀ x ∈ (O q s).support, Inv x.2)
    (hdet : ∀ q s, Inv s → stop q s = false → ∃ r, O q s = PMF.pure r)
    (prog : Prog Q R α) (s : σ) (hs : Inv s) :
    twoPass O stop prog s =
      (splitRun O stop prog s).bind fun o => (resume O o).bind fun x =>
        (resume O o).map fun x' => (x, x') := by
  rw [twoPass, runLog_eq, PMF.bind_bind, ← splitLog_map_fst, PMF.bind_map]
  refine bind_congr_support _ fun oL hoL => ?_
  rw [PMF.bind_map]
  congr 1; funext x
  simp only [Function.comp_apply]
  rw [runFrom_eq_resume O stop Inv hInv hdet prog s hs oL hoL]

section Answer

variable {T : Type} [Fintype T] [Nonempty T]

/-- With the stopping query answered through a uniform challenge, the two passes run the two
continuations on **independent uniform challenges**. -/
theorem twoPass_eq_answer (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (Inv : σ → Prop)
    (hInv : ∀ q s, Inv s → stop q s = false → ∀ x ∈ (O q s).support, Inv x.2)
    (hdet : ∀ q s, Inv s → stop q s = false → ∃ r, O q s = PMF.pure r)
    (ans : Q → σ → T → R) (upd : Q → σ → T → σ) (prog : Prog Q R α) (s : σ) (hs : Inv s)
    (hstop : ∀ q s' k, Sum.inr (q, s', k) ∈ (splitRun O stop prog s).support →
      O q s' = (Probability.PMF.uniformOfFintype T).map fun c => (ans q s' c, upd q s' c)) :
    twoPass O stop prog s =
      (splitRun O stop prog s).bind fun o => (Probability.PMF.uniformOfFintype T).bind fun c =>
        (Probability.PMF.uniformOfFintype T).bind fun c' => (answer O ans upd o c).bind fun x =>
          (answer O ans upd o c').map fun x' => (x, x') := by
  rw [twoPass_eq O stop Inv hInv hdet prog s hs]
  refine bind_congr_support _ fun o ho => ?_
  have hres : resume O o = (Probability.PMF.uniformOfFintype T).bind fun c => answer O ans upd o c := by
    rcases o with x | ⟨q, s', k⟩
    · simp [resume, answer]
    · rw [show resume O (.inr (q, s', k)) = (O q s').bind fun rs =>
          ProbOracleComp.runWith O (k rs.1) rs.2 from rfl, hstop q s' k ho, PMF.bind_map]
      rfl
  rw [hres, PMF.bind_bind]
  congr 1; funext c
  rw [PMF.bind_comm]
  congr 1; funext x
  rw [PMF.map_bind]

end Answer

/-! ### Recording the answer to the first stopping query -/

/-- The challenger `O` that also records the answer to the first stopping query. -/
noncomputable def recO (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) :
    Q → StateT (σ × Option R) PMF R := fun q st =>
  (O q st.1).map fun rs =>
    (rs.1, (rs.2, if stop q st.1 && st.2.isNone then some rs.1 else st.2))

/-- Stop at a stopping query while nothing is recorded. -/
def stopR (stop : Q → σ → Bool) (q : Q) (st : σ × Option R) : Bool := stop q st.1 && st.2.isNone

/-- The split outcome of the recording challenger, from the split of the original one. -/
def liftO : Outcome Q R σ α → Outcome Q R (σ × Option R) α
  | .inl (a, s) => .inl (a, (s, none))
  | .inr (q, s, k) => .inr (q, (s, none), k)

theorem splitRun_recO (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (s : σ) :
    splitRun (recO O stop) (stopR stop) prog (s, none) = (splitRun O stop prog s).map liftO := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    rw [show splitRun (recO O stop) (stopR stop) (pure a) (s, none) = PMF.pure (.inl (a, (s, none)))
      from rfl, show splitRun O stop (pure a) s = PMF.pure (.inl (a, s)) from rfl, PMF.pure_map]
    rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · simp only [splitRun, PMF.map_bind]
      congr 1; funext i; exact ih i s
    · simp only [splitRun, stopR, Option.isNone_none, Bool.and_true]
      split_ifs with hst
      · rw [PMF.pure_map]; rfl
      · rw [recO, PMF.bind_map, PMF.map_bind]
        congr 1; funext rs
        simp only [Function.comp_apply, Option.isNone_none, Bool.and_true, hst]
        exact ih rs.1 rs.2

/-- Once an answer is recorded, the recording challenger runs as the original one. -/
theorem runWith_recO_some (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (s : σ) (r : R) :
    ProbOracleComp.runWith (recO O stop) prog (s, some r) =
      (ProbOracleComp.runWith O prog s).map fun x => (x.1, (x.2, some r)) := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a => rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl, runWith_liftBind_inl, PMF.map_bind]
      congr 1; funext i; exact ih i s
    · rw [runWith_liftBind_inr, runWith_liftBind_inr, PMF.map_bind, recO, PMF.bind_map]
      congr 1; funext rs
      simp only [Function.comp_apply, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
        ite_false]
      exact ih rs.1 rs.2

/-- `resume` of the recording challenger at a stopping point: the answer is recorded. -/
theorem resume_recO_inr (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (q : Q) (s : σ)
    (k : R → Prog Q R α) (hst : stop q s = true) :
    resume (recO O stop) (.inr (q, (s, none), k)) =
      (O q s).bind fun rs =>
        (ProbOracleComp.runWith O (k rs.1) rs.2).map fun x => (x.1, (x.2, some rs.1)) := by
  show (recO O stop q (s, none)).bind
    (fun rs => ProbOracleComp.runWith (recO O stop) (k rs.1) rs.2) = _
  rw [recO, PMF.bind_map]
  congr 1; funext rs
  simp only [Function.comp_apply, hst, Option.isNone_none, Bool.and_self, ite_true]
  exact runWith_recO_some O stop (k rs.1) rs.2 rs.1

/-! ### Coins as queries -/

/-- **Coins as queries**: every coin node of range `n + 1` becomes a query `Sum.inl n` on an extra
channel, whose answer is decoded by `dec n`; the queries of `prog` become `Sum.inr q`. -/
noncomputable def coinQ (dec : (n : ℕ) → R → Fin (n + 1)) : Prog Q R α → Prog (ℕ ⊕ Q) R α
  | .pure a => .pure a
  | .liftBind (.inl n) k => .liftBind (.inr (.inl n)) fun r => coinQ dec (k (dec n r))
  | .liftBind (.inr q) k => .liftBind (.inr (.inr q)) fun r => coinQ dec (k r)

/-- The host that answers a coin query `Sum.inl n` with the word `enc n i` of a fresh uniform
`i ∈ Fin (n + 1)` (state unchanged) and the other queries by `O`. -/
noncomputable def coinHost (O : Q → StateT σ PMF R) (enc : (n : ℕ) → Fin (n + 1) → R) :
    ℕ ⊕ Q → StateT σ PMF R
  | .inl n => fun s => (ProbComp.unifOracle n).map fun i => (enc n i, s)
  | .inr q => O q

/-- **Coins as queries is exact**: answered by fresh uniform coins, the transformed program runs
as the original one (joint law of result and challenger state). -/
theorem runWith_coinQ (O : Q → StateT σ PMF R) (enc : (n : ℕ) → Fin (n + 1) → R)
    (dec : (n : ℕ) → R → Fin (n + 1)) (hde : ∀ n i, dec n (enc n i) = i) (prog : Prog Q R α)
    (s : σ) :
    ProbOracleComp.runWith (coinHost O enc) (coinQ dec prog) s = ProbOracleComp.runWith O prog s := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a => rw [ProbOracleComp.runWith_pure]; rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · rw [runWith_liftBind_inl]
      change ProbOracleComp.runWith (coinHost O enc) (PFunctor.FreeM.liftBind
        (P := ⟨ℕ ⊕ (ℕ ⊕ Q), probOracleSpec fun _ : ℕ ⊕ Q => R⟩) (.inr (.inl n))
        fun r => coinQ dec (cont (dec n r))) s = _
      rw [runWith_liftBind_inr]
      simp only [coinHost, PMF.bind_map]
      congr 1; funext i
      simp only [Function.comp_apply, hde]
      exact ih i s
    · rw [runWith_liftBind_inr]
      change ProbOracleComp.runWith (coinHost O enc) (PFunctor.FreeM.liftBind
        (P := ⟨ℕ ⊕ (ℕ ⊕ Q), probOracleSpec fun _ : ℕ ⊕ Q => R⟩) (.inr (.inr q))
        fun r => coinQ dec (cont r)) s = _
      rw [runWith_liftBind_inr]
      congr 1; funext rs
      exact ih rs.1 rs.2

/-- A unary code for coin values: `i` is the word of `i` ones (for the fair coins of machines,
`n = 1`: `[]` or `[true]`). -/
def bitEnc (n : ℕ) (i : Fin (n + 1)) : List Bool := List.replicate i.val true

/-- Decoding `bitEnc` (unary): the number of leading cells, reduced mod `n + 1`. -/
def bitDec (n : ℕ) (r : List Bool) : Fin (n + 1) :=
  ⟨r.length % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem bitDec_bitEnc (n : ℕ) (i : Fin (n + 1)) : bitDec n (bitEnc n i) = i :=
  Fin.ext (by simp [bitDec, bitEnc, Nat.mod_eq_of_lt i.isLt])

end RewindKit
end Foundations
