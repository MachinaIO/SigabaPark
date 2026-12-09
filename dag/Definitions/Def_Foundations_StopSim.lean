import Definitions.Def_Foundations_CoinLog_StopRun
import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-!
# Stopped simulation of an oracle machine by a closed machine (the law-level kit)

Support for the rewinding reductions of Boneh–Shoup (v0.6), Lemma 19.2 (p. 758) and the proof of
Theorem 19.1 (p. 759). A closed fair-coin machine `N` that simulates an oracle machine `M` *step
by step*, with `M`'s oracle `O` answered inside `N`, gives

* a **coupling** of the split run of `M` against `O` (`Split.splitRun`, up to the first stopping
  query) with the stopped run of `N` (`CoinLog.stopRun`, up to the first stopping state):
  `coupling_of_preSim`;
* a **domination** of the law of `M`'s run against `O` (`ProbOracleComp.runWith`) by the law of
  `N`'s continuation (`CoinLog.contLaw`), through two observations `g` (of `M`'s output and
  oracle state) and `h` (of `N`'s configuration): `dom_of_postSim`.

The simulation is given by a relation between `M`'s configuration, clock (fuel) and oracle state
and `N`'s configuration and clock, and the *step conditions*: from related configurations, one step
of `M` with the coin `b` (an ordinary step, or a query answered by `O`) is matched by one step of
`N` **with the same coin** `b`, followed by finitely many steps of `N` that do not depend on their
coins (`DetPath`), ending in related configurations. In `PreSim` the oracle answers every
non-stopping query by a point mass (the challenger is deterministic before the stopping point), and
a stopping query is matched by `N` reaching a state of `stop` at which a given relation `Stop`
holds. Nothing here is specific to a primitive.

## Main definitions

* `progC M f c`: the program of the oracle machine `M` from the configuration `c` with `f` steps
  left on its clock (`progC M A.time (initialConfig x)` is `M.runOracle A.time x`, `progC_init`);
* `stepO M c q b`: one step of `M` in the live state `q` with the coin `b`: an ordinary step, or a
  query with its continuation configuration;
* `stepB N b c`, `DetPath N stop n c c'`: steps of the closed machine; `n` coin-independent steps
  through live states outside `stop`;
* `Reach`, `PreSim`, `PostSim`: the step conditions.

## Main results

* `splitRun_progC_succ`, `runWith_progC_succ`: one step of the split run and of the run;
* `stopRun_detPath`, `contLaw_detPath`, `stopRun_succ_live`, `contLaw_succ_live`;
* **`coupling_of_preSim`** and **`dom_of_postSim`**.
-/

namespace Foundations
namespace StopSim

open Cslib Turing MultiTapeMachine MultiTapePTM Split CoinLog
open scoped ENNReal

/-! ### Split runs of binds and samples -/

section Prog

variable {Q R σ α β : Type}

theorem splitRun_bind (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (prog : Prog Q R α)
    (f : α → Prog Q R β) (s : σ) :
    splitRun O stop (prog >>= f) s = (splitRun O stop prog s).bind fun o => match o with
      | .inl (a, s') => splitRun O stop (f a) s'
      | .inr (q, s', k) => PMF.pure (.inr (q, s', fun r => k r >>= f)) := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure a =>
    rw [show splitRun O stop (pure a) s = PMF.pure (.inl (a, s)) from rfl, PMF.pure_bind]
    rfl
  | lift_bind a cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases a with n | q
    · simp only [splitRun, PMF.bind_bind]
      rw [show (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => R⟩)
          (Sum.inl n) cont >>= f) = PFunctor.FreeM.liftBind (Sum.inl n) (fun i => cont i >>= f)
          from rfl]
      simp only [splitRun]
      congr 1; funext i; exact ih i s
    · rw [show (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => R⟩)
          (Sum.inr q) cont >>= f) = PFunctor.FreeM.liftBind (Sum.inr q) (fun i => cont i >>= f)
          from rfl]
      simp only [splitRun]
      split_ifs
      · rw [PMF.pure_bind]
      · rw [PMF.bind_bind]; congr 1; funext rs; exact ih rs.1 rs.2

theorem splitRun_sample (O : Q → StateT σ PMF R) (stop : Q → σ → Bool) (p : ProbComp α)
    (s : σ) :
    splitRun O stop (ProbOracleComp.sample (spec := fun _ : Q => R) p) s =
      (ProbComp.eval p).map fun a => .inl (a, s) := by
  induction p using PFunctor.FreeM.induction with
  | pure a =>
    rw [ProbOracleComp.sample_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  | lift_bind n cont ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rw [show ProbOracleComp.sample (spec := fun _ : Q => R)
        (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) n cont) =
        PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Q, probOracleSpec fun _ : Q => R⟩) (Sum.inl n)
          (fun i => ProbOracleComp.sample (cont i)) from rfl]
    simp only [splitRun]
    rw [show ProbComp.eval (PFunctor.FreeM.liftBind (P := ⟨ℕ, unifSpec⟩) n cont) =
        (ProbComp.unifOracle n).bind fun i => ProbComp.eval (cont i) from rfl, PMF.map_bind]
    congr 1; funext i; exact ih i

end Prog

/-! ### The program of an oracle machine from a configuration -/

variable {kA ops : ℕ} {SA : Type} {xA : List Bool}

/-- The program of the oracle machine `M` from `c` with `f` steps left on its clock. -/
noncomputable def progC (M : MultiTapePTM kA Bool SA (Fin ops)) (f : ℕ)
    (c : Config kA Bool SA (Fin ops) xA) : Prog (Fin ops × List Bool) (List Bool) (List Bool) :=
  M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op w => ProbOracleComp.query (op, w)) f c

theorem progC_init (M : MultiTapePTM kA Bool SA (Fin ops)) (f : ℕ) (x : List Bool) :
    progC M f (M.initialConfig x) = M.runOracle f x := rfl

/-- One step of `M` in the live state `q` with the coin `b`: an ordinary step (`inl`), or a query
(`inr`: the query and the configuration after its answer). -/
def stepO (M : MultiTapePTM kA Bool SA (Fin ops)) (c : Config kA Bool SA (Fin ops) xA) (q : SA)
    (b : Bool) :
    Config kA Bool SA (Fin ops) xA ⊕
      ((Fin ops × List Bool) × (List Bool → Config kA Bool SA (Fin ops) xA)) :=
  match M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
  | .step a sy mv => .inl (c.step a sy mv)
  | .query op nx => .inr ((op, (c.channels op).queryBuffer), fun r => c.receive op nx r)

/-- The program after one step. -/
noncomputable def progAfter (M : MultiTapePTM kA Bool SA (Fin ops)) (f : ℕ)
    (c : Config kA Bool SA (Fin ops) xA) (q : SA) (b : Bool) :
    Prog (Fin ops × List Bool) (List Bool) (List Bool) :=
  match stepO M c q b with
  | .inl c' => progC M f c'
  | .inr (qq, g) => ProbOracleComp.query (spec := fun _ : Fin ops × List Bool => List Bool) qq >>=
      fun r => progC M f (g r)

theorem progC_succ (M : MultiTapePTM kA Bool SA (Fin ops)) (f : ℕ)
    (c : Config kA Bool SA (Fin ops) xA) (q : SA) (hq : c.tapes.state = some q) :
    progC M (f + 1) c = ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun b =>
      progAfter M f c q b := by
  rw [progC, runFrom_succ]
  simp only [hq]
  congr 1; funext b
  simp only [progAfter, stepO]
  cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b <;> rfl

theorem progC_halted (M : MultiTapePTM kA Bool SA (Fin ops)) (f : ℕ)
    (c : Config kA Bool SA (Fin ops) xA) (hq : c.tapes.state = none) :
    progC M f c = pure c.tapes.output := by
  rcases f with _ | f
  · exact MultiTapePTM.runFrom_zero _ _ _ _
  · rw [progC, runFrom_succ]; simp only [hq]

theorem progC_zero (M : MultiTapePTM kA Bool SA (Fin ops)) (c : Config kA Bool SA (Fin ops) xA) :
    progC M 0 c = pure c.tapes.output := MultiTapePTM.runFrom_zero _ _ _ _

section Runs

variable {σ : Type} (O : Fin ops × List Bool → StateT σ PMF (List Bool))
  (stopQ : Fin ops × List Bool → σ → Bool) (M : MultiTapePTM kA Bool SA (Fin ops))

/-- The split run after one step with the coin `b`. -/
noncomputable def splitAfter (f : ℕ) (c : Config kA Bool SA (Fin ops) xA) (q : SA) (b : Bool)
    (s : σ) : PMF (Outcome (Fin ops × List Bool) (List Bool) σ (List Bool)) :=
  match stepO M c q b with
  | .inl c' => splitRun O stopQ (progC M f c') s
  | .inr (qq, g) => if stopQ qq s then PMF.pure (.inr (qq, s, fun r => progC M f (g r)))
      else (O qq s).bind fun rs => splitRun O stopQ (progC M f (g rs.1)) rs.2

theorem splitRun_progAfter (f : ℕ) (c : Config kA Bool SA (Fin ops) xA) (q : SA) (b : Bool)
    (s : σ) : splitRun O stopQ (progAfter M f c q b) s = splitAfter O stopQ M f c q b s := by
  unfold progAfter splitAfter
  rcases stepO M c q b with c' | ⟨qq, g⟩
  · rfl
  · show splitRun O stopQ (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ (Fin ops × List Bool),
      probOracleSpec fun _ : Fin ops × List Bool => List Bool⟩) (Sum.inr qq)
        (fun r => progC M f (g r))) s = _
    simp only [splitRun]

theorem splitRun_progC_succ (f : ℕ) (c : Config kA Bool SA (Fin ops) xA) (q : SA)
    (hq : c.tapes.state = some q) (s : σ) :
    splitRun O stopQ (progC M (f + 1) c) s =
      (Probability.PMF.uniformOfFintype Bool).bind fun b => splitAfter O stopQ M f c q b s := by
  rw [progC_succ M f c q hq, splitRun_bind, splitRun_sample, ProbComp.eval_uniform, PMF.bind_map]
  congr 1; funext b
  simp only [Function.comp_apply]
  exact splitRun_progAfter O stopQ M f c q b s

/-- The run after one step with the coin `b`. -/
noncomputable def runAfter (f : ℕ) (c : Config kA Bool SA (Fin ops) xA) (q : SA) (b : Bool)
    (s : σ) : PMF (List Bool × σ) :=
  match stepO M c q b with
  | .inl c' => ProbOracleComp.runWith O (progC M f c') s
  | .inr (qq, g) => (O qq s).bind fun rs => ProbOracleComp.runWith O (progC M f (g rs.1)) rs.2

theorem runWith_progC_succ (f : ℕ) (c : Config kA Bool SA (Fin ops) xA) (q : SA)
    (hq : c.tapes.state = some q) (s : σ) :
    ProbOracleComp.runWith O (progC M (f + 1) c) s =
      (Probability.PMF.uniformOfFintype Bool).bind fun b => runAfter O M f c q b s := by
  rw [runWith_eq_bind_split O (fun _ _ => false), splitRun_progC_succ O _ M f c q hq, PMF.bind_bind]
  congr 1; funext b
  unfold splitAfter runAfter
  rcases stepO M c q b with c' | ⟨qq, g⟩
  · exact (runWith_eq_bind_split O (fun _ _ => false) _ s).symm
  · simp only [Bool.false_eq_true, ite_false, PMF.bind_bind]
    congr 1; funext rs
    exact (runWith_eq_bind_split O (fun _ _ => false) _ _).symm

end Runs

/-! ### Steps of the closed machine -/

section Closed

variable {k : ℕ} {SN : Type} {xN : List Bool} (N : MultiTapePTM k Bool SN)

/-- One step of the closed machine with the coin `b`. -/
def stepB (b : Bool) (c : Config k Bool SN Empty xN) : Config k Bool SN Empty xN :=
  (N.withCoin b).step c

/-- `n` coin-independent steps from `c` to `c'`, through live states outside `stop`. -/
def DetPath (stop : SN → Bool) : ℕ → Config k Bool SN Empty xN → Config k Bool SN Empty xN → Prop
  | 0, c, c' => c' = c
  | n + 1, c, c' => (∃ q, c.tapes.state = some q ∧ stop q = false) ∧
      stepB N true c = stepB N false c ∧ DetPath stop n (stepB N true c) c'

theorem bind_const_bool {X : Type} (F : Bool → PMF X) (h : F true = F false) :
    (Probability.PMF.uniformOfFintype Bool).bind F = F true := by
  have : F = fun _ => F true := by funext b; cases b <;> simp [h]
  rw [this, PMF.bind_const]

theorem stopRun_succ_live (stop : SN → Bool) (t : ℕ) (c : Config k Bool SN Empty xN) (q : SN)
    (hq : c.tapes.state = some q) (hs : stop q = false) :
    stopRun N stop (t + 1) c =
      (Probability.PMF.uniformOfFintype Bool).bind fun b => stopRun N stop t (stepB N b c) := by
  simp only [stopRun, hq, hs, Bool.false_eq_true, ite_false]
  rfl

theorem stopRun_detPath (stop : SN → Bool) (t : ℕ) :
    ∀ (n : ℕ) (c c' : Config k Bool SN Empty xN), DetPath N stop n c c' →
      stopRun N stop (t + n) c = stopRun N stop t c' := by
  intro n
  induction n with
  | zero => intro c c' h; rw [DetPath] at h; subst h; rfl
  | succ n ih =>
    intro c c' h
    obtain ⟨⟨q, hq, hs⟩, hd, hp⟩ := h
    rw [show t + (n + 1) = (t + n) + 1 by omega, stopRun_succ_live N stop _ c q hq hs,
      bind_const_bool _ (by rw [hd])]
    exact ih _ _ hp

theorem stopRun_stopped (stop : SN → Bool) (t : ℕ) (c : Config k Bool SN Empty xN) (q : SN)
    (hq : c.tapes.state = some q) (hs : stop q = true) : stopRun N stop t c = PMF.pure (c, t) := by
  rcases t with _ | t
  · rfl
  · simp only [stopRun, hq, hs, ite_true]

theorem contLaw_succ (t : ℕ) (c : Config k Bool SN Empty xN) :
    contLaw N (t + 1) c =
      (Probability.PMF.uniformOfFintype Bool).bind fun b => contLaw N t (stepB N b c) := by
  rw [contLaw, BitString.uniformList_succ, PMF.map_bind]
  congr 1; funext b
  rw [PMF.map_comp]
  rfl

theorem contLaw_detPath (stop : SN → Bool) (t : ℕ) :
    ∀ (n : ℕ) (c c' : Config k Bool SN Empty xN), DetPath N stop n c c' →
      contLaw N (t + n) c = contLaw N t c' := by
  intro n
  induction n with
  | zero => intro c c' h; rw [DetPath] at h; subst h; rfl
  | succ n ih =>
    intro c c' h
    obtain ⟨-, hd, hp⟩ := h
    rw [show t + (n + 1) = (t + n) + 1 by omega, contLaw_succ, bind_const_bool _ (by rw [hd])]
    exact ih _ _ hp

theorem contLaw_add (n t : ℕ) (c : Config k Bool SN Empty xN) :
    contLaw N (n + t) c =
      (BitString.uniformList n).bind fun cs => contLaw N t (N.runClosedConfigFromCoins cs c) := by
  rw [contLaw, BitString.uniformList_add, PMF.map_bind]
  congr 1; funext cs
  rw [PMF.map_comp, contLaw]
  congr 1; funext cs'
  simp only [Function.comp_apply]
  exact runClosed_append N cs cs' c

/-- One matched step: `N` is live (outside `stop`) at `cN`, steps with the coin `b`, then makes
`n` coin-independent steps (outside `stop`) to `c'`, with `t'` steps left, where `P c' t'`. -/
def Reach (stop : SN → Bool) (cN : Config k Bool SN Empty xN) (t : ℕ) (b : Bool)
    (P : Config k Bool SN Empty xN → ℕ → Prop) : Prop :=
  (∃ q, cN.tapes.state = some q ∧ stop q = false) ∧
    ∃ n c' t', t = t' + n + 1 ∧ DetPath N stop n (stepB N b cN) c' ∧ P c' t'

/-- One matched step for continuations (no stopping states). -/
def ReachC (cN : Config k Bool SN Empty xN) (t : ℕ) (b : Bool)
    (P : Config k Bool SN Empty xN → ℕ → Prop) : Prop :=
  ∃ n c' t', t = t' + n + 1 ∧ DetPath N (fun _ => false) n (stepB N b cN) c' ∧ P c' t'

end Closed

/-! ### The coupling up to the stopping point -/

section Pre

variable {k : ℕ} {SN : Type} {xN : List Bool} {σ : Type}

/-- **The step conditions before the stopping point**: from `Rel`-related configurations, every
step of `M` with the coin `b` is matched (`Reach`) by `N` with the coin `b`; a non-stopping query
is answered by a point mass of `O`; a stopping query leads `N` to a state of `stop` where `Stop`
holds of the query, the oracle state and `M`'s continuation. -/
structure PreSim (M : MultiTapePTM kA Bool SA (Fin ops)) (N : MultiTapePTM k Bool SN)
    (stop : SN → Bool) (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (stopQ : Fin ops × List Bool → σ → Bool)
    (Rel : Config kA Bool SA (Fin ops) xA → ℕ → σ → Config k Bool SN Empty xN → ℕ → Prop)
    (Stop : Fin ops × List Bool → σ → (List Bool → Prog (Fin ops × List Bool) (List Bool) (List Bool)) →
      Config k Bool SN Empty xN → ℕ → Prop) : Prop where
  step : ∀ cA f s cN t q b c', Rel cA (f + 1) s cN t → cA.tapes.state = some q →
    stepO M cA q b = .inl c' → Reach N stop cN t b (Rel c' f s)
  query : ∀ cA f s cN t q b qq g, Rel cA (f + 1) s cN t → cA.tapes.state = some q →
    stepO M cA q b = .inr (qq, g) → stopQ qq s = false →
    ∃ a s', O qq s = PMF.pure (a, s') ∧ Reach N stop cN t b (Rel (g a) f s')
  stopq : ∀ cA f s cN t q b qq g, Rel cA (f + 1) s cN t → cA.tapes.state = some q →
    stepO M cA q b = .inr (qq, g) → stopQ qq s = true →
    Reach N stop cN t b fun c' t' => (∃ q', c'.tapes.state = some q' ∧ stop q' = true) ∧
      Stop qq s (fun r => progC M f (g r)) c' t'

variable {M : MultiTapePTM kA Bool SA (Fin ops)} {N : MultiTapePTM k Bool SN} {stop : SN → Bool}
  {O : Fin ops × List Bool → StateT σ PMF (List Bool)} {stopQ : Fin ops × List Bool → σ → Bool}
  {Rel : Config kA Bool SA (Fin ops) xA → ℕ → σ → Config k Bool SN Empty xN → ℕ → Prop}
  {Stop : Fin ops × List Bool → σ → (List Bool → Prog (Fin ops × List Bool) (List Bool) (List Bool)) →
      Config k Bool SN Empty xN → ℕ → Prop}

/-- The property of a coupled pair: at a stopping query, `Stop` holds. -/
def StopOK (Stop : Fin ops × List Bool → σ → (List Bool → Prog (Fin ops × List Bool) (List Bool) (List Bool)) →
      Config k Bool SN Empty xN → ℕ → Prop)
    (z : Outcome (Fin ops × List Bool) (List Bool) σ (List Bool) × (Config k Bool SN Empty xN × ℕ)) :
    Prop :=
  ∀ qq s k', z.1 = .inr (qq, s, k') → Stop qq s k' z.2.1 z.2.2

/-- The coupling when `M`'s run has ended: a point mass on the left. -/
theorem coupling_done (o : List Bool) (s : σ) (t : ℕ) (cN : Config k Bool SN Empty xN) :
    ∃ J : PMF (Outcome (Fin ops × List Bool) (List Bool) σ (List Bool) × (Config k Bool SN Empty xN × ℕ)),
      J.map Prod.fst = PMF.pure (.inl (o, s)) ∧ J.map Prod.snd = stopRun N stop t cN ∧
      ∀ z ∈ J.support, StopOK Stop z := by
  refine ⟨(stopRun N stop t cN).map fun y => (.inl (o, s), y), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_const _ _
  · rw [PMF.map_comp]; exact PMF.map_id _
  · intro z hz qq s' k' h
    rw [PMF.support_map] at hz
    obtain ⟨y, -, rfl⟩ := hz
    cases h

/-- **The coupling**: from `Rel`-related configurations, a joint law of the split run of `M`
against `O` and the stopped run of `N`, under which `Stop` holds at every stopping query. -/
theorem coupling_of_preSim (h : PreSim M N stop O stopQ Rel Stop) :
    ∀ (f : ℕ) (cA : Config kA Bool SA (Fin ops) xA) (s : σ) (cN : Config k Bool SN Empty xN)
      (t : ℕ), Rel cA f s cN t →
      ∃ J : PMF (Outcome (Fin ops × List Bool) (List Bool) σ (List Bool) ×
          (Config k Bool SN Empty xN × ℕ)),
        J.map Prod.fst = splitRun O stopQ (progC M f cA) s ∧
        J.map Prod.snd = stopRun N stop t cN ∧ ∀ z ∈ J.support, StopOK Stop z := by
  intro f
  induction f with
  | zero =>
    intro cA s cN t _
    rw [progC_zero]
    exact coupling_done _ _ _ _
  | succ f ih =>
    intro cA s cN t hr
    cases hq : cA.tapes.state with
    | none =>
      rw [progC_halted M _ cA hq]
      exact coupling_done _ _ _ _
    | some q =>
      rw [splitRun_progC_succ O stopQ M f cA q hq]
      -- one coupling per coin
      have hb : ∀ b : Bool, (∃ qN, cN.tapes.state = some qN ∧ stop qN = false) ∧ 1 ≤ t ∧
          ∃ J : PMF (Outcome (Fin ops × List Bool) (List Bool) σ (List Bool) ×
            (Config k Bool SN Empty xN × ℕ)),
          J.map Prod.fst = splitAfter O stopQ M f cA q b s ∧
          J.map Prod.snd = stopRun N stop (t - 1) (stepB N b cN) ∧
          ∀ z ∈ J.support, StopOK Stop z := by
        intro b
        cases hst : stepO M cA q b with
        | inl c' =>
          obtain ⟨hl, n, cN', t', rfl, hp, hr'⟩ := h.step cA f s cN t q b c' hr hq hst
          refine ⟨hl, by omega, ?_⟩
          obtain ⟨J, h1, h2, h3⟩ := ih c' s cN' t' hr'
          refine ⟨J, ?_, ?_, h3⟩
          · rw [h1]; simp only [splitAfter, hst]
          · rw [h2, show t' + n + 1 - 1 = t' + n by omega, stopRun_detPath N stop t' n _ _ hp]
        | inr qg =>
          obtain ⟨qq, g⟩ := qg
          cases hs : stopQ qq s with
          | false =>
            obtain ⟨a, s', hO, hl, n, cN', t', rfl, hp, hr'⟩ :=
              h.query cA f s cN t q b qq g hr hq hst hs
            refine ⟨hl, by omega, ?_⟩
            obtain ⟨J, h1, h2, h3⟩ := ih (g a) s' cN' t' hr'
            refine ⟨J, ?_, ?_, h3⟩
            · rw [h1]; simp only [splitAfter, hst, hs, hO, Bool.false_eq_true, ite_false,
                PMF.pure_bind]
            · rw [h2, show t' + n + 1 - 1 = t' + n by omega, stopRun_detPath N stop t' n _ _ hp]
          | true =>
            obtain ⟨hl, n, cN', t', rfl, hp, ⟨q', hq', hs'⟩, hS⟩ :=
              h.stopq cA f s cN t q b qq g hr hq hst hs
            refine ⟨hl, by omega, PMF.pure (.inr (qq, s, fun r => progC M f (g r)), (cN', t')),
              ?_, ?_, ?_⟩
            · rw [PMF.pure_map]; simp only [splitAfter, hst, hs, ite_true]
            · rw [PMF.pure_map, show t' + n + 1 - 1 = t' + n by omega,
                stopRun_detPath N stop t' n _ _ hp, stopRun_stopped N stop t' cN' q' hq' hs']
            · intro z hz qq' s' k' hzk
              rw [PMF.mem_support_pure_iff] at hz
              subst hz
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hzk
              obtain ⟨rfl, rfl, rfl⟩ := hzk
              exact hS
      obtain ⟨⟨qN, hqN, hsN⟩, ht, -⟩ := hb true
      choose hb1 hb2 J hJ using hb
      refine ⟨(Probability.PMF.uniformOfFintype Bool).bind J, ?_, ?_, ?_⟩
      · rw [PMF.map_bind]; congr 1; funext b; exact (hJ b).1
      · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by omega⟩
        rw [PMF.map_bind, stopRun_succ_live N stop t0 cN qN hqN hsN]
        congr 1; funext b
        rw [(hJ b).2.1]; rfl
      · intro z hz
        rw [PMF.mem_support_bind_iff] at hz
        obtain ⟨b, -, hz⟩ := hz
        exact (hJ b).2.2 z hz

end Pre

/-! ### The domination after the stopping point -/

section Post

variable {k : ℕ} {SN : Type} {xN : List Bool} {σ V : Type}

/-- **The step conditions of a continuation**: from `Rel2`-related configurations, every step of
`M` with the coin `b` is matched (`ReachC`) by `N` with the coin `b`, every query is answered by a
point mass of `O`, and when `M`'s run ends with an observation `g = some v`, every continuation of
`N` is observed by `h` as `some v`. -/
structure PostSim (M : MultiTapePTM kA Bool SA (Fin ops)) (N : MultiTapePTM k Bool SN)
    (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (Rel2 : Config kA Bool SA (Fin ops) xA → ℕ → σ → Config k Bool SN Empty xN → ℕ → Prop)
    (g : List Bool × σ → Option V) (h : Config k Bool SN Empty xN → Option V) : Prop where
  done : ∀ cA f s cN t v, Rel2 cA f s cN t → (cA.tapes.state = none ∨ f = 0) →
    g (cA.tapes.output, s) = some v → ∀ y ∈ (contLaw N t cN).support, h y = some v
  step : ∀ cA f s cN t q b c', Rel2 cA (f + 1) s cN t → cA.tapes.state = some q →
    stepO M cA q b = .inl c' → ReachC N cN t b (Rel2 c' f s)
  query : ∀ cA f s cN t q b qq gg, Rel2 cA (f + 1) s cN t → cA.tapes.state = some q →
    stepO M cA q b = .inr (qq, gg) →
    ∃ a s', O qq s = PMF.pure (a, s') ∧ ReachC N cN t b (Rel2 (gg a) f s')

theorem map_apply_eq_one {X Y : Type} (μ : PMF X) (h : X → Y) (y : Y)
    (hy : ∀ x ∈ μ.support, h x = y) : (μ.map h) y = 1 := by
  rw [PMF.apply_eq_one_iff, PMF.support_map]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact hy x hx
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨x, hx⟩ := μ.support_nonempty
    exact ⟨x, hx, hy x hx⟩

theorem bind_le_bind {X Y Y' : Type} (μ : PMF X) (F : X → PMF Y) (G : X → PMF Y') (y : Y) (y' : Y')
    (h : ∀ x, F x y ≤ G x y') : (μ.bind F) y ≤ (μ.bind G) y' := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun x => mul_le_mul' le_rfl (h x)

variable {M : MultiTapePTM kA Bool SA (Fin ops)} {N : MultiTapePTM k Bool SN}
  {O : Fin ops × List Bool → StateT σ PMF (List Bool)}
  {Rel2 : Config kA Bool SA (Fin ops) xA → ℕ → σ → Config k Bool SN Empty xN → ℕ → Prop}
  {g : List Bool × σ → Option V} {h : Config k Bool SN Empty xN → Option V}

/-- **The domination**: from `Rel2`-related configurations, the observation `g` of `M`'s run
against `O` is dominated by the observation `h` of `N`'s continuation. -/
theorem dom_of_postSim (hp : PostSim M N O Rel2 g h) :
    ∀ (f : ℕ) (cA : Config kA Bool SA (Fin ops) xA) (s : σ) (cN : Config k Bool SN Empty xN)
      (t : ℕ), Rel2 cA f s cN t → ∀ v,
        ((ProbOracleComp.runWith O (progC M f cA) s).map g) (some v) ≤
          ((contLaw N t cN).map h) (some v) := by
  have hdone : ∀ (f : ℕ) (cA : Config kA Bool SA (Fin ops) xA) (s : σ)
      (cN : Config k Bool SN Empty xN) (t : ℕ), Rel2 cA f s cN t →
      (cA.tapes.state = none ∨ f = 0) → progC M f cA = pure cA.tapes.output → ∀ v,
        ((ProbOracleComp.runWith O (progC M f cA) s).map g) (some v) ≤
          ((contLaw N t cN).map h) (some v) := by
    intro f cA s cN t hr hd hpr v
    rw [hpr, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
    split_ifs with hv
    · rw [map_apply_eq_one _ _ _ (hp.done cA f s cN t v hr hd hv.symm)]
    · exact bot_le
  intro f
  induction f with
  | zero => intro cA s cN t hr; exact hdone 0 cA s cN t hr (Or.inr rfl) (progC_zero M cA)
  | succ f ih =>
    intro cA s cN t hr v
    cases hq : cA.tapes.state with
    | none => exact hdone _ cA s cN t hr (Or.inl hq) (progC_halted M _ cA hq) v
    | some q =>
      have hb : ∀ b : Bool, 1 ≤ t ∧ ((runAfter O M f cA q b s).map g) (some v) ≤
          ((contLaw N (t - 1) (stepB N b cN)).map h) (some v) := by
        intro b
        cases hst : stepO M cA q b with
        | inl c' =>
          obtain ⟨n, cN', t', rfl, hd, hr'⟩ := hp.step cA f s cN t q b c' hr hq hst
          refine ⟨by omega, ?_⟩
          rw [show t' + n + 1 - 1 = t' + n by omega, contLaw_detPath N _ t' n _ _ hd]
          simp only [runAfter, hst]
          exact ih c' s cN' t' hr' v
        | inr qg =>
          obtain ⟨qq, gg⟩ := qg
          obtain ⟨a, s', hO, n, cN', t', rfl, hd, hr'⟩ := hp.query cA f s cN t q b qq gg hr hq hst
          refine ⟨by omega, ?_⟩
          rw [show t' + n + 1 - 1 = t' + n by omega, contLaw_detPath N _ t' n _ _ hd]
          simp only [runAfter, hst, hO, PMF.pure_bind]
          exact ih (gg a) s' cN' t' hr' v
      obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by have := (hb true).1; omega⟩
      rw [runWith_progC_succ O M f cA q hq s, contLaw_succ, PMF.map_bind, PMF.map_bind]
      exact bind_le_bind _ _ _ _ _ fun b => (hb b).2

end Post

end StopSim
end Foundations
