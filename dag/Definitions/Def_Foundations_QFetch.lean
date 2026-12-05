import Definitions.Def_Foundations_Lamport_Reduction
import Definitions.Def_Foundations_InlineRelay
import SigabaNeoStd.Machines.Inline.InitFix

/-!
# Fetching an input by a query: the fetch kit

`Foundations.LamportR.QFetchKit` asks for a machine transformer `F ops w N : Machine ops →
Machine (ops + 1)` such that `F ops w N A` queries its new (last) channel with the fixed word `w`
and then runs `A` **on the answer** (of at most `N` bits), `A`'s channels being the first `ops`
channels. This file builds it (`fetchM`) and proves its law and cost, closing
`Foundations.LamportR.qFetchKit_exists`.

## The machine (`fetchPTM w N M`)

The work tapes are those of `A`; the control states are (`FState`)

1. `inl i`, `i ≤ |w|`: write `w_i` on the query buffer of the last channel; at `i = |w|`, submit
   it (`|w| + 1` steps);
2. `inr (inl (i, acc))`, `i ≤ N`: read the answer cell `i` of the last channel into the
   accumulator `acc` (a word of at most `N` bits kept in the control state, `Relay.WordLe N`) and
   move its answer head; after cell `N` start `A` (`N + 1` steps);
3. `inr (inr ⟨acc, q⟩)`: `A` on the fixed input `acc` (the core's `Inline.fixInput`), with its
   channels relabelled to the first `ops` channels (`relab`).

So the prefix takes exactly `|w| + N + 2` steps whatever the answer, and the clock
`|w| + N + 2 + A.time` gives `A` exactly its own clock.

## Proof

* `lawA_relab`: a machine whose transitions are those of `M` with the states embedded and the
  channels relabelled runs as `M` against the restricted oracle (`embC`: the extra channel is
  left alone);
* `law_write`, `law_query`, `law_read`: the three prefix phases, by `law_succ_det` /
  `law_succ_live`;
* `runWith_fetchM`: the law, `cost_fetchM_le`: `cost ≤ fetchC ops |w| N · cost A` (the states
  are multiplied by a factor depending only on `|w|` and `N`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.QFetch

open SigabaNeo SigabaNeo.Inline Cslib Turing Foundations.Relay

/-! ### Relabelling the channels -/

section Relabel

variable {k ops : ℕ}

/-- Data on `ops + 1` channels from data on the first `ops` and a value for the last one. -/
def liftL {α : Type} (d : α) (f : Fin ops → α) : Fin (ops + 1) → α := Fin.lastCases d f

@[simp] theorem liftL_last {α : Type} (d : α) (f : Fin ops → α) : liftL d f (Fin.last ops) = d :=
  Fin.lastCases_last

@[simp] theorem liftL_castSucc {α : Type} (d : α) (f : Fin ops → α) (o : Fin ops) :
    liftL d f o.castSucc = f o :=
  Fin.lastCases_castSucc o

/-- An instruction with its successor state embedded and its channels the first `ops` ones. -/
def relab {S S' : Type} (emb : S → S') :
    MultiTapeMachine.Action k Bool S (Fin ops) → MultiTapeMachine.Action k Bool S' (Fin (ops + 1))
  | .step a sy mv => .step { a with state := a.state.map emb } (liftL none sy) (liftL 0 mv)
  | .query o nx => .query o.castSucc (emb nx)

/-- A configuration with its state embedded, its channels the first `ops` ones, and the last
channel in the state `chL`. -/
def embC {S S' : Type} {x : List Bool} (emb : S → S') (chL : MultiTapeMachine.Channel Bool)
    (c : MultiTapeMachine.Config k Bool S (Fin ops) x) :
    MultiTapeMachine.Config k Bool S' (Fin (ops + 1)) x :=
  ⟨c.tapes.mapState (Option.map emb), liftL chL c.channels⟩

variable {S S' : Type} {x : List Bool} (emb : S → S') (chL : MultiTapeMachine.Channel Bool)

theorem embC_step (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (a : Turing.Action k Bool S)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embC emb chL c).step { a with state := a.state.map emb } (liftL none sy) (liftL 0 mv) =
      embC emb chL (c.step a sy mv) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · rfl
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [embC, MultiTapeMachine.Config.step]
    · simp [embC, MultiTapeMachine.Config.step]

theorem embC_receive (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (o : Fin ops) (nx : S)
    (ans : List Bool) :
    (embC emb chL c).receive o.castSucc (emb nx) ans = embC emb chL (c.receive o nx ans) := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · rfl
  · funext o'
    refine Fin.lastCases ?_ (fun o' => ?_) o'
    · have : Fin.last ops ≠ o.castSucc := (Fin.castSucc_lt_last o).ne'
      simp [embC, MultiTapeMachine.Config.receive, Function.update_of_ne this]
    · by_cases h : o' = o
      · subst h; simp [embC, MultiTapeMachine.Config.receive]
      · have h' : o'.castSucc ≠ o.castSucc := fun e => h (Fin.castSucc_injective _ e)
        simp [embC, MultiTapeMachine.Config.receive, Function.update_of_ne h,
          Function.update_of_ne h']

/-- **Relabelled machines run as the original one** against the restricted oracle, the extra
channel left alone. -/
theorem lawA_relab {σ : Type} (M : MultiTapePTM k Bool S (Fin ops))
    (M' : MultiTapePTM k Bool S' (Fin (ops + 1)))
    (htr : ∀ q inp work ans bit, M'.tr (emb q) inp work ans bit =
      relab emb (M.tr q inp work (fun o => ans o.castSucc) bit))
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) :
    ∀ (n : ℕ) (c : MultiTapeMachine.Config k Bool S (Fin ops) x) (s : σ),
      ProbOracleComp.runWith O (M'.runOracleConfigFrom n (embC emb chL c)) s =
        (ProbOracleComp.runWith (fun q => O (q.1.castSucc, q.2)) (M.runOracleConfigFrom n c) s).map
          (fun r => (embC emb chL r.1, r.2)) := by
  intro n
  induction n with
  | zero =>
    intro c s
    rw [law_zero, law_zero, PMF.pure_map]
  | succ n ih =>
    intro c s
    cases hc : c.tapes.state with
    | none =>
      have hc' : (embC emb chL c).tapes.state = none := by simp [embC, hc, Cfg.mapState]
      rw [law_halted _ _ _ _ _ hc', law_halted _ _ _ _ _ hc, PMF.pure_map]
    | some q =>
      have hc' : (embC emb chL c).tapes.state = some (emb q) := by
        simp [embC, hc, Cfg.mapState]
      rw [law_succ_live _ _ _ _ _ hc', law_succ_live _ _ _ _ _ hc, PMF.map_bind]
      congr 1
      funext bit
      have hin : (embC emb chL c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
      have hwk : (embC emb chL c).tapes.workTapeSymbols = c.tapes.workTapeSymbols := rfl
      have hans : (fun o : Fin ops => (embC emb chL c).answerSymbols o.castSucc) =
          c.answerSymbols := by
        funext o
        simp [embC, MultiTapeMachine.Config.answerSymbols]
      rw [htr, hin, hwk, hans]
      cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
      | step a sy mv =>
        simp only [relab, stepLaw]
        rw [embC_step, ih]
      | query o nx =>
        simp only [relab, stepLaw]
        have hb : ((embC emb chL c).channels o.castSucc).queryBuffer =
            (c.channels o).queryBuffer := by simp [embC]
        rw [hb, PMF.map_bind]
        congr 1
        funext r
        rw [embC_receive, ih]

end Relabel

/-! ### The fetch machine -/

section Fetch

variable {k ops : ℕ} {SA : Type} (w : List Bool) (N : ℕ)

/-- The states of `A` on an accumulated input. -/
abbrev AState (SA : Type) (N : ℕ) : Type := Σ acc : WordLe N, SA × Fin (acc.1.length + 2)

/-- The states of the fetch machine: writing, reading, running `A`. -/
abbrev FState (SA : Type) (wl N : ℕ) : Type :=
  Fin (wl + 1) ⊕ (Fin (N + 1) × WordLe N) ⊕ AState SA N

/-- Append a read symbol to the accumulator (when it has room). -/
def readAcc {N : ℕ} (acc : WordLe N) : Option Bool → WordLe N
  | some b => if h : acc.1.length < N then ⟨acc.1 ++ [b], by simp; omega⟩ else acc
  | none => acc

/-- The empty accumulator. -/
def emptyAcc (N : ℕ) : WordLe N := ⟨[], by simp⟩

/-- The accumulator after reading the cells `0, …, i − 1` of the answer `a`. -/
def readN {N : ℕ} (a : List Bool) : ℕ → WordLe N
  | 0 => emptyAcc N
  | i + 1 => readAcc (readN a i) a[i]?

/-- An idle step to the state `q`. -/
def goA {S : Type} (q : Option S) : Turing.Action k Bool S := ⟨0, fun _ => (none, 0), none, q⟩

/-- The writing state `i`. -/
def wSt (SA : Type) (i : ℕ) : FState SA w.length N := .inl ⟨min i w.length, by omega⟩

/-- The reading state `i` with the accumulator `acc`. -/
def rSt (SA : Type) (i : ℕ) (acc : WordLe N) : FState SA w.length N :=
  .inr (.inl (⟨min i N, by omega⟩, acc))

/-- The state `q` of `A` on the accumulated input `acc`. -/
def aSt {SA : Type} (acc : WordLe N) (q : SA × Fin (acc.1.length + 2)) : FState SA w.length N :=
  .inr (.inr ⟨acc, q⟩)

/-- The transitions of the fetch machine. -/
def fetchTr (M : MultiTapePTM k Bool SA (Fin ops)) :
    FState SA w.length N → Option Bool → (Fin k → Option Bool) → (Fin (ops + 1) → Option Bool) →
      Bool → MultiTapeMachine.Action k Bool (FState SA w.length N) (Fin (ops + 1))
  | .inl i, _, _, _, _ =>
    if h : i.val < w.length then
      .step (goA (some (wSt w N SA (i.val + 1)))) (liftL (some w[i.val]) (fun _ => none))
        (fun _ => 0)
    else .query (Fin.last ops) (rSt w N SA 0 (emptyAcc N))
  | .inr (.inl (i, acc)), _, _, ans, _ =>
    .step (goA (some (if i.val < N then rSt w N SA (i.val + 1) (readAcc acc (ans (Fin.last ops)))
        else aSt w N (readAcc acc (ans (Fin.last ops))) (M.initial, 1))))
      (fun _ => none) (liftL 1 (fun _ => 0))
  | .inr (.inr ⟨acc, q⟩), inp, work, ans, bit =>
    relab (aSt w N acc) ((fixInput M acc.1).tr q inp work (fun o => ans o.castSucc) bit)

/-- **The fetch machine**: write `w` on the last channel and submit it, read at most `N` bits of
the answer into the control state, run `M` on them. -/
def fetchPTM (M : MultiTapePTM k Bool SA (Fin ops)) :
    MultiTapePTM k Bool (FState SA w.length N) (Fin (ops + 1)) where
  initial := wSt w N SA 0
  tr q inp work ans := fun bit => fetchTr w N M q inp work ans bit

/-- A configuration of the fetch machine in the state `q`, with blank tapes, the last channel in
the state `chL` and the other channels empty. -/
def cfgAt {x : List Bool} (q : FState SA w.length N) (chL : MultiTapeMachine.Channel Bool) :
    MultiTapeMachine.Config k Bool (FState SA w.length N) (Fin (ops + 1)) x :=
  ⟨Cfg.init q x, liftL chL (fun _ => {})⟩

theorem cfgAt_step {x : List Bool} (q q' : FState SA w.length N)
    (chL : MultiTapeMachine.Channel Bool) (b : Option Bool) (d : SignType) :
    (cfgAt (k := k) (ops := ops) (x := x) w N q chL).step (goA (some q'))
        (liftL b (fun _ => none)) (liftL d (fun _ => 0)) =
      cfgAt w N q' ⟨chL.queryBuffer ++ b.toList, chL.answer, chL.answerPos + d⟩ := by
  refine MultiTapeMachine.Config.ext ?_ ?_
  · refine Cfg.ext rfl ?_ rfl rfl rfl
    show moveInputPos (1 : Fin (x.length + 2)) 0 = 1
    exact moveInputPos_zero _
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [cfgAt, MultiTapeMachine.Config.step]
    · simp [cfgAt, MultiTapeMachine.Config.step]

variable (M : MultiTapePTM k Bool SA (Fin ops)) {σ : Type}
  (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- **The writing phase.** -/
theorem law_write (s : σ) : ∀ d i, i + d = w.length → ∀ rest,
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom (d + rest)
      (cfgAt (x := x) w N (wSt w N SA i) ⟨w.take i, [], 0⟩)) s =
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom rest
      (cfgAt (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩)) s := by
  intro d
  induction d with
  | zero =>
    intro i h rest
    obtain rfl : i = w.length := by omega
    rw [Nat.zero_add, List.take_length]
  | succ d ih =>
    intro i h rest
    have hi : i < w.length := by omega
    have hmin : min i w.length = i := by omega
    rw [show d + 1 + rest = (d + rest) + 1 by omega]
    rw [law_succ_det (q := wSt w N SA i) (action := goA (some (wSt w N SA (i + 1))))
      (symbol := liftL (some w[i]) (fun _ => none)) (move := liftL 0 (fun _ => 0))]
    · rw [cfgAt_step]
      have key : ∀ ch : MultiTapeMachine.Channel Bool, ch = ⟨w.take (i + 1), [], 0⟩ →
          ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom (d + rest)
            (cfgAt (x := x) w N (wSt w N SA (i + 1)) ch)) s =
          ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom rest
            (cfgAt (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩)) s := by
        rintro ch rfl
        exact ih (i + 1) (by omega) rest
      apply key
      refine MultiTapeMachine.Channel.ext ?_ rfl (by simp)
      show w.take i ++ [w[i]] = _
      exact (List.take_succ_eq_append_getElem hi).symm
    · rfl
    · intro bit
      have hm : (fun _ : Fin (ops + 1) => (0 : SignType)) = liftL 0 (fun _ => 0) := by
        funext o; refine Fin.lastCases ?_ (fun o => ?_) o <;> simp
      simp only [fetchPTM, fetchTr, wSt, hmin, hi, dif_pos, cfgAt]
      rw [hm]

/-- **The query.** -/
theorem law_query (s : σ) (rest : ℕ) :
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom (rest + 1)
      (cfgAt (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩)) s =
    (O (Fin.last ops, w) s).bind fun r =>
      ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom rest
        (cfgAt (x := x) w N (rSt w N SA 0 (emptyAcc N)) ⟨[], r.1, 0⟩)) r.2 := by
  rw [law_succ_live (q := wSt w N SA w.length) _ _ _ _ _ rfl]
  have htr : ∀ bit, (fetchPTM w N M).tr (wSt w N SA w.length)
      (cfgAt (k := k) (ops := ops) (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩).tapes.inputSymbol
      (cfgAt (k := k) (ops := ops) (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩).tapes.workTapeSymbols
      (cfgAt (k := k) (ops := ops) (x := x) w N (wSt w N SA w.length) ⟨w, [], 0⟩).answerSymbols bit =
      .query (Fin.last ops) (rSt w N SA 0 (emptyAcc N)) := by
    intro bit
    simp [fetchPTM, fetchTr, wSt]
  simp only [htr, stepLaw]
  have hb : ((cfgAt (k := k) (ops := ops) (x := x) w N (wSt w N SA w.length)
      ⟨w, [], 0⟩).channels (Fin.last ops)).queryBuffer = w := by simp [cfgAt]
  rw [PMF.bind_const, hb]
  congr 1
  funext r
  congr 2
  refine MultiTapeMachine.Config.ext rfl ?_
  funext o
  refine Fin.lastCases ?_ (fun o => ?_) o
  · simp [cfgAt, MultiTapeMachine.Config.receive]
  · have : o.castSucc ≠ Fin.last ops := (Fin.castSucc_lt_last o).ne
    simp [cfgAt, MultiTapeMachine.Config.receive, Function.update_of_ne this]

/-- The configuration after the reading phase. -/
def cfgFin (a : List Bool) : MultiTapeMachine.Config k Bool (FState SA w.length N) (Fin (ops + 1)) x :=
  cfgAt w N (aSt w N (readN a (N + 1)) (M.initial, 1)) ⟨[], a, ((N + 1 : ℕ) : ℤ)⟩

/-- **The reading phase.** -/
theorem law_read (a : List Bool) (s : σ) : ∀ d i, i + d = N → ∀ rest,
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom (d + 1 + rest)
      (cfgAt (x := x) w N (rSt w N SA i (readN a i)) ⟨[], a, (i : ℤ)⟩)) s =
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracleConfigFrom rest
      (cfgFin w N M (x := x) a)) s := by
  have hans : ∀ i : ℕ, (cfgAt (k := k) (ops := ops) (x := x) w N (rSt w N SA i (readN a i))
      ⟨[], a, (i : ℤ)⟩).answerSymbols (Fin.last ops) = a[i]? := by
    intro i
    simp [cfgAt, MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol]
  intro d
  induction d with
  | zero =>
    intro i h rest
    have hiN : i = N := by omega
    rw [hiN, show 0 + 1 + rest = rest + 1 by omega]
    rw [law_succ_det (q := rSt w N SA N (readN a N))
      (action := goA (some (aSt w N (readN a (N + 1)) (M.initial, 1))))
      (symbol := liftL none (fun _ => none)) (move := liftL 1 (fun _ => 0))]
    · rw [cfgAt_step]
      rfl
    · rfl
    · intro bit
      have hs : (fun _ : Fin (ops + 1) => (none : Option Bool)) = liftL none (fun _ => none) := by
        funext o; refine Fin.lastCases ?_ (fun o => ?_) o <;> simp
      have h2 := hans N
      simp only [rSt, min_self] at h2
      have key : ∀ X : Option Bool, X = a[N]? →
          (MultiTapeMachine.Action.step (goA (some (aSt w N (readAcc (readN a N) X) (M.initial, 1))))
            (fun _ => none) (liftL 1 (fun _ => 0)) :
            MultiTapeMachine.Action k Bool (FState SA w.length N) (Fin (ops + 1))) =
          .step (goA (some (aSt w N (readN a (N + 1)) (M.initial, 1))))
            (liftL none (fun _ => none)) (liftL 1 (fun _ => 0)) := by
        rintro X rfl
        rw [← hs]
        rfl
      simp only [fetchPTM, fetchTr, rSt, min_self, lt_irrefl, ite_false]
      exact key _ h2
  | succ d ih =>
    intro i h rest
    have hi : i < N := by omega
    have hmin : min i N = i := by omega
    rw [show d + 1 + 1 + rest = (d + 1 + rest) + 1 by omega]
    rw [law_succ_det (q := rSt w N SA i (readN a i))
      (action := goA (some (rSt w N SA (i + 1) (readN a (i + 1)))))
      (symbol := liftL none (fun _ => none)) (move := liftL 1 (fun _ => 0))]
    · rw [cfgAt_step]
      have e : (⟨[] ++ (none : Option Bool).toList, a, (i : ℤ) + ((1 : SignType) : ℤ)⟩ :
          MultiTapeMachine.Channel Bool) = ⟨[], a, ((i + 1 : ℕ) : ℤ)⟩ := by
        simp
      rw [e]
      exact ih (i + 1) (by omega) rest
    · rfl
    · intro bit
      have hs : (fun _ : Fin (ops + 1) => (none : Option Bool)) = liftL none (fun _ => none) := by
        funext o; refine Fin.lastCases ?_ (fun o => ?_) o <;> simp
      have h2 := hans i
      simp only [rSt, hmin] at h2
      simp only [fetchPTM, fetchTr, rSt, hmin, hi, ite_true, readN]
      rw [h2, hs]

theorem cfgFin_eq (a : List Bool) :
    cfgFin w N M (x := x) a = embC (aSt w N (readN a (N + 1))) ⟨[], a, ((N + 1 : ℕ) : ℤ)⟩
      (fixCfg (x := x) (M.initialConfig (readN (N := N) a (N + 1)).1)) := by
  refine MultiTapeMachine.Config.ext rfl ?_
  funext o
  refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cfgFin, cfgAt, embC, fixCfg] <;> rfl

/-- The total clock: `|w|` writing steps, the query, `N + 1` reading steps, then `T` steps of `A`. -/
def fetchTime (T : ℕ) : ℕ := w.length + ((N + 1 + T) + 1)

/-- **The law of the fetch machine.** -/
theorem runWith_fetchPTM (T : ℕ) (s : σ) :
    ProbOracleComp.runWith O ((fetchPTM w N M).runOracle (fetchTime w N T) x) s =
      (O (Fin.last ops, w) s).bind fun r =>
        ProbOracleComp.runWith (fun q => O (q.1.castSucc, q.2))
          (M.runOracle T (readN (N := N) r.1 (N + 1)).1) r.2 := by
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
  have hinit : (fetchPTM w N M).initialConfig x =
      cfgAt (x := x) w N (wSt w N SA 0) ⟨w.take 0, [], 0⟩ := by
    refine MultiTapeMachine.Config.ext rfl ?_
    funext o
    refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cfgAt] <;> rfl
  rw [hinit, fetchTime, law_write w N M O s w.length 0 (by omega), law_query, PMF.map_bind]
  congr 1
  funext r
  have hr := law_read w N M O (x := x) r.1 r.2 N 0 (by omega) T
  simp only [Nat.cast_zero] at hr
  rw [show (readN (N := N) r.1 0) = emptyAcc N from rfl] at hr
  rw [show N + 1 + T = N + 1 + T from rfl, hr, cfgFin_eq,
    lawA_relab (aSt w N (readN r.1 (N + 1))) _ (fixInput M (readN (N := N) r.1 (N + 1)).1)
      (fetchPTM w N M) (fun q inp work ans bit => rfl) O,
    MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
  have hfix := lawA_fixInput (x := x) M (fun q => O (q.1.castSucc, q.2)) T
    (M.initialConfig (readN (N := N) r.1 (N + 1)).1) r.2
  unfold lawA at hfix
  rw [hfix, PMF.map_comp, PMF.map_comp]
  rfl

theorem readN_eq (a : List Bool) (ha : a.length ≤ N) : ∀ i, i ≤ N + 1 →
    (readN (N := N) a i).1 = a.take i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [readN]
    have h := ih (by omega)
    by_cases hia : i < a.length
    · rw [List.getElem?_eq_getElem hia]
      have hl : (readN (N := N) a i).1.length < N := by
        rw [h, List.length_take]; omega
      simp only [readAcc, hl, dif_pos]
      rw [h, List.take_succ, List.getElem?_eq_getElem hia]
      rfl
    · rw [List.getElem?_eq_none (by omega)]
      simp only [readAcc]
      rw [h, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

end Fetch

/-! ### The machine and its cost -/

section Mach

open Classical in
/-- **The fetch transformer** on explicit machines. -/
noncomputable def fetchM (ops : ℕ) (w : List Bool) (N : ℕ) (A : Machine ops) : Machine (ops + 1) :=
  Machine.ofPTMOps (fetchPTM w N A.machine) (fetchTime w N A.time)

theorem runWith_fetchM (ops : ℕ) (w : List Bool) (N : ℕ) (A : Machine ops) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ) :
    (fetchM ops w N A).runWith O x s =
      (O (Fin.last ops, w) s).bind fun r =>
        A.runWith (fun q => O (q.1.castSucc, q.2)) (readN (N := N) r.1 (N + 1)).1 r.2 := by
  rw [fetchM, Machine.runWith_ofPTMOps, runWith_fetchPTM]
  rfl

/-- The factor of the number of states. -/
noncomputable def stK (wl N : ℕ) : ℕ :=
  (wl + 1) + (N + 1) * Fintype.card (WordLe N) + Fintype.card (WordLe N) * (N + 2)

theorem card_FState_le (SA : Type) [Fintype SA] (wl N : ℕ) (h : 1 ≤ Fintype.card SA) :
    Fintype.card (FState SA wl N) ≤ stK wl N * Fintype.card SA := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_sigma]
  have hs : ∑ acc : WordLe N, Fintype.card (SA × Fin (acc.1.length + 2)) ≤
      Fintype.card (WordLe N) * (Fintype.card SA * (N + 2)) := by
    calc ∑ acc : WordLe N, Fintype.card (SA × Fin (acc.1.length + 2))
        ≤ ∑ _acc : WordLe N, Fintype.card SA * (N + 2) := by
          refine Finset.sum_le_sum fun acc _ => ?_
          rw [Fintype.card_prod, Fintype.card_fin]
          have := acc.2
          exact Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 : wl + 1 ≤ (wl + 1) * Fintype.card SA := Nat.le_mul_of_pos_right _ h
  have h2 : (N + 1) * Fintype.card (WordLe N) ≤ (N + 1) * Fintype.card (WordLe N) * Fintype.card SA :=
    Nat.le_mul_of_pos_right _ h
  calc _ ≤ wl + 1 + ((N + 1) * Fintype.card (WordLe N) +
        Fintype.card (WordLe N) * (Fintype.card SA * (N + 2))) :=
        Nat.add_le_add_left (Nat.add_le_add_left hs _) _
    _ ≤ (wl + 1) * Fintype.card SA + ((N + 1) * Fintype.card (WordLe N) * Fintype.card SA +
        Fintype.card (WordLe N) * (Fintype.card SA * (N + 2))) :=
        Nat.add_le_add h1 (Nat.add_le_add_right h2 _)
    _ = _ := by unfold stK; ring

/-- **The cost factor of the fetch transformer**: depends only on `|w|` and `N`. -/
noncomputable def fetchC (_ops wl N : ℕ) : ℕ :=
  wl + N + 3 + 3 * stK wl N * (7 + Nat.size (stK wl N))

theorem cost_fetchM_le (ops : ℕ) (w : List Bool) (N : ℕ) (A : Machine ops) :
    (fetchM ops w N A).cost ≤ fetchC ops w.length N * A.cost := by
  have hS : 1 ≤ A.states := Fin.pos A.machine.initial
  have hcard : Fintype.card (FState (Fin A.states) w.length N) ≤ stK w.length N * A.states := by
    have := card_FState_le (Fin A.states) w.length N (by simpa using hS)
    simpa using this
  set S' := Fintype.card (FState (Fin A.states) w.length N) with hS'
  set K := stK w.length N with hK
  have hd : (fetchM ops w N A).descLen =
      6 * S' * 3 ^ A.tapes * 3 ^ (ops + 1) * Machine.entryBits A.tapes S' (ops + 1) := by
    rw [fetchM, Machine.descLen_ofPTMOps]
  have he : Machine.entryBits A.tapes S' (ops + 1) ≤
      (7 + Nat.size K) * Machine.entryBits A.tapes A.states ops := by
    have h1 := size_add_le' ops 1
    have h2 : Nat.size S' ≤ Nat.size (K * A.states) := Nat.size_le_size hcard
    have h3 := size_mul_le' K A.states
    have h4 : Nat.size 1 = 1 := by decide
    simp only [Machine.entryBits] at *
    nlinarith
  have hD : (fetchM ops w N A).descLen ≤ 3 * K * (7 + Nat.size K) * A.descLen := by
    rw [hd, Machine.descLen, pow_succ]
    calc 6 * S' * 3 ^ A.tapes * (3 ^ ops * 3) * Machine.entryBits A.tapes S' (ops + 1)
        ≤ 6 * (K * A.states) * 3 ^ A.tapes * (3 ^ ops * 3) *
          ((7 + Nat.size K) * Machine.entryBits A.tapes A.states ops) := by gcongr
      _ = _ := by ring
  have hT : (fetchM ops w N A).time = w.length + N + 2 + A.time := by
    simp only [fetchM, Machine.time_ofPTMOps, fetchTime]; ring
  have hc := A.one_le_cost
  unfold Machine.cost at hc ⊢
  rw [hT, fetchC]
  set C := 3 * K * (7 + Nat.size K)
  have e1 : w.length + N + 2 ≤ (w.length + N + 2) * (A.time + A.descLen) :=
    Nat.le_mul_of_pos_right _ hc
  have e2 : C * A.descLen ≤ C * (A.time + A.descLen) := Nat.mul_le_mul_left _ (by omega)
  calc w.length + N + 2 + A.time + (fetchM ops w N A).descLen
      ≤ w.length + N + 2 + A.time + C * A.descLen := Nat.add_le_add_left hD _
    _ ≤ (w.length + N + 2) * (A.time + A.descLen) + (A.time + A.descLen) +
        C * (A.time + A.descLen) := by linarith
    _ = _ := by ring

end Mach

/-- **The fetch kit.** -/
noncomputable def kit : LamportR.QFetchKit fetchC where
  F := fetchM
  law ops w N A σ O x s hN := by
    rw [runWith_fetchM]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    rw [readN_eq N r.1 (hN r hr) (N + 1) le_rfl, List.take_of_length_le (by have := hN r hr; omega)]
  cost_le := cost_fetchM_le

end Foundations.QFetch
