import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay
import SigabaNeoStd.Machines.FromPTM
import Mathlib.Data.Nat.Size

/-!
# Coin logging and replay for closed fair-coin machines (machine level)

Machine-level support for the rewinding reductions of Boneh–Shoup (v0.6), Lemma 19.2 (p. 758)
and the proof of Theorem 19.1 (p. 759). The law-level kit `Def_Foundations_RewindKit` shows that a
rewinding attacker can be realized by **logging the coins** of a run up to a stopping point and
**re-running from the start** on the logged coins, then fresh ones. This file builds the two
machine transformers that do this for a **closed** fair-coin machine (cslib-frontier's
`MultiTapePTM k Bool S`, no oracle channels; e.g. an oracle adversary with its challenger already
inlined), each with **one extra work tape** and **step-exact** simulation (one step of the
transformer per step of the source, so the clock is unchanged and the cost is linear):

* `logPTM M stop` (pass 1): runs `M`; while no state of `stop` has been reached, the coin of
  every step is also written on the extra tape (the *log*) and the log head moves right. States
  `S × Bool` (the flag "still logging").
* `replPTM M` (pass 2): runs `M`; the coin of each step is the bit under the log head if that cell
  is not blank (and the log head moves right), else the machine's own fresh coin. States `S`.

## Main results

* `run_logPTM` (fixed coins): from `config cfg on (tapeOfList L) |L|`, the run of `logPTM` on the
  coins `cs` is `config` of the run of `M` on `cs`, with the log extended by `logRun M stop cs cfg on`
  (`logRun`: the coins of the steps taken before the first stopping state).
* `run_replPTM` (fixed coins): from `configR cfg (tapeOfList (L₀ ++ L)) |L₀|`, the run of `replPTM`
  on `cs` is `configR` of the run of `M` on `mix L cs` (the logged coins first, then `cs`).
* `logRun_prefix`: the log is a prefix of the coins; `mix_eq`: `mix L cs = L ++ cs.drop |L|` when
  `|L| ≤ |cs|`; `map_mix_uniformList`: `(uniformList T).map (mix L) = (uniformList (T - |L|)).map (L ++ ·)`.
* Laws (fresh fair coins, via cslib-frontier's `eval_runClosedConfigFrom_eq_map_coins`):
  `eval_logPTM`, `eval_replPTM`.
* **`twoPass_closed`** (the rewinding identity at machine level): the configuration pair "pass 1
  with log, then pass 2 on that log with independent fresh coins" is distributed as two
  continuations, on independent coins, from the configuration `M.runClosedConfigFromCoins L cfg`
  reached on the logged prefix `L` (`L = cs.take |L|`).
* Sizes: `card_logS` (`2 |S|` states), `k + 1` tapes; `descLen_ofPTM_logPTM_le`,
  `descLen_ofPTM_replPTM_le`: the description length of the transformed machine is at most `12`
  (resp. `6`) times that of the source (both as `Machine.ofPTM`); the clock is unchanged.

Nothing here is specific to a primitive.
-/

namespace Foundations
namespace CoinLog

open Cslib Turing MultiTapeMachine MultiTapePTM

variable {k : ℕ} {S : Type} {input : List Bool}

/-! ### Preliminaries on closed fixed-coin runs -/

theorem step_halted (m : MultiTapeMachine k Bool S Empty Id) (cfg : Config k Bool S Empty input)
    (h : cfg.tapes.state = none) : m.step cfg = cfg := by
  simp [MultiTapeMachine.step, h]

theorem runClosed_halted (M : MultiTapePTM k Bool S) (cs : List Bool)
    (cfg : Config k Bool S Empty input) (h : cfg.tapes.state = none) :
    M.runClosedConfigFromCoins cs cfg = cfg := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    rw [runClosedConfigFromCoins, List.foldl_cons, step_halted _ _ h]
    exact ih

theorem runClosed_cons (M : MultiTapePTM k Bool S) (b : Bool) (cs : List Bool)
    (cfg : Config k Bool S Empty input) :
    M.runClosedConfigFromCoins (b :: cs) cfg =
      M.runClosedConfigFromCoins cs ((M.withCoin b).step cfg) := rfl

theorem runClosed_append (M : MultiTapePTM k Bool S) (cs cs' : List Bool)
    (cfg : Config k Bool S Empty input) :
    M.runClosedConfigFromCoins (cs ++ cs') cfg =
      M.runClosedConfigFromCoins cs' (M.runClosedConfigFromCoins cs cfg) := by
  simp [runClosedConfigFromCoins, List.foldl_append]

theorem tapeOfList_append_length (L : List Bool) (b : Bool) :
    Function.update (tapeOfList L) (L.length : ℤ) (some b) = tapeOfList (L ++ [b]) := by
  funext z
  rcases z with n | n
  · by_cases hn : n = L.length
    · subst hn
      rw [show (Int.ofNat L.length : ℤ) = ((L.length : ℕ) : ℤ) from rfl, Function.update_self]
      rw [tapeOfList_ofNat]; simp
    · have h : (Int.ofNat n : ℤ) ≠ (L.length : ℤ) := fun h' => hn (Int.ofNat.inj h')
      rw [Function.update_of_ne h, show (Int.ofNat n : ℤ) = ((n : ℕ) : ℤ) from rfl,
        tapeOfList_ofNat, tapeOfList_ofNat]
      rcases Nat.lt_or_gt_of_ne hn with hl | hl
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rfl

/-! ### Pass 1: the coin-logging transformer -/

/-- A source action, lifted with the log tape: the coin `bit` is written and the log head moves
right when `on`, else the log tape is untouched. -/
def liftAct (a : Turing.Action k Bool S) (on bit : Bool) : Turing.Action (k + 1) Bool (S × Bool) where
  inputTape := a.inputTape
  workTapes := Fin.lastCases (if on then (some (some bit), 1) else (none, 0)) a.workTapes
  output := a.output
  state := a.state.map fun q => (q, on)

/-- **The coin-logging transformer**: `M` with one extra (last) work tape on which the coin of
every step is written while no state of `stop` has been reached. -/
def logPTM (M : MultiTapePTM k Bool S) (stop : S → Bool) :
    MultiTapePTM (k + 1) Bool (S × Bool) where
  initial := (M.initial, true)
  tr qf sym work _ := fun bit =>
    match M.tr qf.1 sym (fun i => work i.castSucc) Empty.elim bit with
    | .step a _ _ => .step (liftAct a (qf.2 && !stop qf.1) bit) Empty.elim (fun _ => 0)
    | .query o _ => o.elim

/-- The configuration of `logPTM`: a source configuration, the logging flag, the log tape and its
head. -/
def config (cfg : Config k Bool S Empty input) (on : Bool) (tape : ℤ → Option Bool) (pos : ℤ) :
    Config (k + 1) Bool (S × Bool) Empty input where
  tapes :=
    { state := cfg.tapes.state.map fun q => (q, on)
      inputPos := cfg.tapes.inputPos
      workTapes := Fin.lastCases tape cfg.tapes.workTapes
      workTapePos := Fin.lastCases pos cfg.tapes.workTapePos
      output := cfg.tapes.output }
  channels := fun o => o.elim

theorem config_halted (cfg : Config k Bool S Empty input) (on on' : Bool) (tape : ℤ → Option Bool)
    (pos : ℤ) (h : cfg.tapes.state = none) : config cfg on tape pos = config cfg on' tape pos := by
  simp [config, h]

/-- One step of `logPTM` with the coin `bit`, from a live configuration. -/
theorem step_logPTM (M : MultiTapePTM k Bool S) (stop : S → Bool) (bit : Bool)
    (cfg : Config k Bool S Empty input) (on : Bool) (L : List Bool) (q : S)
    (hq : cfg.tapes.state = some q) :
    ((logPTM M stop).withCoin bit).step (config cfg on (tapeOfList L) L.length) =
      config ((M.withCoin bit).step cfg) (on && !stop q)
        (tapeOfList (L ++ if on && !stop q then [bit] else []))
        (L ++ if on && !stop q then [bit] else []).length := by
  have hs : (config cfg on (tapeOfList L) L.length).tapes.state = some (q, on) := by
    simp [config, hq]
  rw [MultiTapeMachine.step, hs, MultiTapeMachine.step, hq]
  simp only [withCoin, logPTM]
  have hsym : (config cfg on (tapeOfList L) L.length).tapes.inputSymbol = cfg.tapes.inputSymbol :=
    rfl
  have hwork : (fun i : Fin k => (config cfg on (tapeOfList L) L.length).tapes.workTapeSymbols
      i.castSucc) = cfg.tapes.workTapeSymbols := by
    funext i; simp [config, Cfg.workTapeSymbols]
  have hans : (Empty.elim : Empty → Option Bool) = cfg.answerSymbols := funext fun o => o.elim
  rw [hsym, hwork]
  cases hM : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim bit with
  | query o _ => exact o.elim
  | step a sy mv =>
    rw [← hans, hM]
    simp only
    apply Config.ext
    · apply Cfg.ext
      · simp [config, liftAct, Config.step, Turing.Action.apply]
      · simp [config, liftAct, Config.step, Turing.Action.apply]
      · funext i
        induction i using Fin.lastCases with
        | last =>
          cases hb : (on && !stop q)
          · simp [config, liftAct, Config.step, Turing.Action.apply]
          · simp [config, liftAct, Config.step, Turing.Action.apply, tapeOfList_append_length]
        | cast i => simp [config, liftAct, Config.step, Turing.Action.apply]
      · funext i
        induction i using Fin.lastCases with
        | last =>
          cases hb : (on && !stop q)
          · simp [config, liftAct, Config.step, Turing.Action.apply]
          · simp [config, liftAct, Config.step, Turing.Action.apply]
        | cast i => simp [config, liftAct, Config.step, Turing.Action.apply]
      · simp [config, liftAct, Config.step, Turing.Action.apply]
    · funext o; exact o.elim

/-- The coins logged by a run of `M` on `cs` from `cfg` with the flag `on`, and the final flag:
the coins of the steps taken before the first state of `stop` (none once halted). -/
def logRun (M : MultiTapePTM k Bool S) (stop : S → Bool) :
    List Bool → Config k Bool S Empty input → Bool → List Bool × Bool
  | [], _, on => ([], on)
  | b :: cs, cfg, on =>
    match cfg.tapes.state with
    | none => ([], on)
    | some q =>
      ((if on && !stop q then [b] else []) ++
          (logRun M stop cs ((M.withCoin b).step cfg) (on && !stop q)).1,
        (logRun M stop cs ((M.withCoin b).step cfg) (on && !stop q)).2)

/-- **Pass 1, fixed coins.** -/
theorem run_logPTM (M : MultiTapePTM k Bool S) (stop : S → Bool) (cs : List Bool) :
    ∀ (cfg : Config k Bool S Empty input) (on : Bool) (L : List Bool),
      (logPTM M stop).runClosedConfigFromCoins cs (config cfg on (tapeOfList L) L.length) =
        config (M.runClosedConfigFromCoins cs cfg) (logRun M stop cs cfg on).2
          (tapeOfList (L ++ (logRun M stop cs cfg on).1))
          (L ++ (logRun M stop cs cfg on).1).length := by
  induction cs with
  | nil => intro cfg on L; simp [logRun]; rfl
  | cons b cs ih =>
    intro cfg on L
    cases hq : cfg.tapes.state with
    | none =>
      have hc : (config cfg on (tapeOfList L) L.length).tapes.state = none := by simp [config, hq]
      rw [runClosed_halted _ _ _ hc, runClosed_halted _ _ _ hq]
      simp [logRun, hq]
    | some q =>
      rw [runClosed_cons, step_logPTM M stop b cfg on L q hq, ih, runClosed_cons]
      simp [logRun, hq, List.append_assoc]

/-- The log is a prefix of the coins. -/
theorem logRun_prefix (M : MultiTapePTM k Bool S) (stop : S → Bool) (cs : List Bool) :
    ∀ (cfg : Config k Bool S Empty input) (on : Bool),
      (logRun M stop cs cfg on).1 = cs.take (logRun M stop cs cfg on).1.length := by
  induction cs with
  | nil => intro cfg on; simp [logRun]
  | cons b cs ih =>
    intro cfg on
    cases hq : cfg.tapes.state with
    | none => simp [logRun, hq]
    | some q =>
      cases hb : (on && !stop q)
      · -- logging is off from now on: the rest of the log is empty
        have hoff : ∀ (cs : List Bool) (cfg : Config k Bool S Empty input),
            (logRun M stop cs cfg false).1 = [] := by
          intro cs
          induction cs with
          | nil => intro cfg; simp [logRun]
          | cons b cs ih' =>
            intro cfg
            cases hq' : cfg.tapes.state with
            | none => simp [logRun, hq']
            | some q' => simp [logRun, hq', ih']
        simp [logRun, hq, hb, hoff]
      · simp only [logRun, hq, hb, ite_true, List.singleton_append, List.length_cons,
          List.take_succ_cons]
        exact congrArg (b :: ·) (ih _ _)

/-! ### Pass 2: the replay transformer -/

/-- A source action, lifted with the log tape: the log head moves right when `adv`. -/
def replAct (a : Turing.Action k Bool S) (adv : Bool) : Turing.Action (k + 1) Bool S where
  inputTape := a.inputTape
  workTapes := Fin.lastCases (none, if adv then 1 else 0) a.workTapes
  output := a.output
  state := a.state

/-- **The replay transformer**: `M` whose coin at each step is the bit under the head of the extra
(last) work tape if it is not blank (the head then moves right), else the fresh coin. -/
def replPTM (M : MultiTapePTM k Bool S) : MultiTapePTM (k + 1) Bool S where
  initial := M.initial
  tr q sym work _ := fun bit =>
    match M.tr q sym (fun i => work i.castSucc) Empty.elim ((work (Fin.last k)).getD bit) with
    | .step a _ _ => .step (replAct a (work (Fin.last k)).isSome) Empty.elim (fun _ => 0)
    | .query o _ => o.elim

/-- The configuration of `replPTM`: a source configuration, the log tape and its head. -/
def configR (cfg : Config k Bool S Empty input) (tape : ℤ → Option Bool) (pos : ℤ) :
    Config (k + 1) Bool S Empty input where
  tapes :=
    { state := cfg.tapes.state
      inputPos := cfg.tapes.inputPos
      workTapes := Fin.lastCases tape cfg.tapes.workTapes
      workTapePos := Fin.lastCases pos cfg.tapes.workTapePos
      output := cfg.tapes.output }
  channels := fun o => o.elim

/-- The coins used by the replay: the logged coins first, then the fresh ones. -/
def mix : List Bool → List Bool → List Bool
  | _, [] => []
  | [], cs => cs
  | l :: L, _ :: cs => l :: mix L cs

theorem mix_eq : ∀ (L cs : List Bool), L.length ≤ cs.length → mix L cs = L ++ cs.drop L.length
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp at h
  | l :: L, _ :: cs, h => by
    simp only [mix, List.cons_append, List.length_cons, List.drop_succ_cons]
    rw [mix_eq L cs (by simpa using h)]

theorem mix_nil (cs : List Bool) : mix [] cs = cs := by cases cs <;> rfl

theorem tapeOfList_at (L₀ L : List Bool) :
    tapeOfList (L₀ ++ L) (L₀.length : ℤ) = L.head? := by
  rw [tapeOfList_ofNat, List.getElem?_append_right le_rfl, Nat.sub_self]
  cases L <;> rfl

/-- One step of `replPTM` with the coin `bit`, from a live configuration. -/
theorem step_replPTM (M : MultiTapePTM k Bool S) (bit : Bool) (cfg : Config k Bool S Empty input)
    (tape : ℤ → Option Bool) (pos : ℤ) (q : S) (hq : cfg.tapes.state = some q) :
    ((replPTM M).withCoin bit).step (configR cfg tape pos) =
      configR ((M.withCoin ((tape pos).getD bit)).step cfg) tape
        (pos + if (tape pos).isSome then 1 else 0) := by
  have hs : (configR cfg tape pos).tapes.state = some q := by simp [configR, hq]
  rw [MultiTapeMachine.step, hs, MultiTapeMachine.step, hq]
  simp only [withCoin, replPTM]
  have hsym : (configR cfg tape pos).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
  have hwork : (fun i : Fin k => (configR cfg tape pos).tapes.workTapeSymbols i.castSucc) =
      cfg.tapes.workTapeSymbols := by
    funext i; simp [configR, Cfg.workTapeSymbols]
  have hlast : (configR cfg tape pos).tapes.workTapeSymbols (Fin.last k) = tape pos := by
    simp [configR, Cfg.workTapeSymbols]
  have hans : (Empty.elim : Empty → Option Bool) = cfg.answerSymbols := funext fun o => o.elim
  rw [hsym, hwork, hlast]
  cases hM : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim
      ((tape pos).getD bit) with
  | query o _ => exact o.elim
  | step a sy mv =>
    rw [← hans, hM]
    simp only
    apply Config.ext
    · apply Cfg.ext
      · simp [configR, replAct, Config.step, Turing.Action.apply]
      · simp [configR, replAct, Config.step, Turing.Action.apply]
      · funext i
        induction i using Fin.lastCases with
        | last => simp [configR, replAct, Config.step, Turing.Action.apply]
        | cast i => simp [configR, replAct, Config.step, Turing.Action.apply]
      · funext i
        induction i using Fin.lastCases with
        | last =>
          cases (tape pos).isSome <;> simp [configR, replAct, Config.step, Turing.Action.apply]
        | cast i => simp [configR, replAct, Config.step, Turing.Action.apply]
      · simp [configR, replAct, Config.step, Turing.Action.apply]
    · funext o; exact o.elim

/-- **Pass 2, fixed coins.** -/
theorem run_replPTM (M : MultiTapePTM k Bool S) (cs : List Bool) :
    ∀ (cfg : Config k Bool S Empty input) (L₀ L : List Bool),
      ∃ pos : ℤ, (replPTM M).runClosedConfigFromCoins cs
          (configR cfg (tapeOfList (L₀ ++ L)) L₀.length) =
        configR (M.runClosedConfigFromCoins (mix L cs) cfg) (tapeOfList (L₀ ++ L)) pos := by
  induction cs with
  | nil => intro cfg L₀ L; exact ⟨L₀.length, by cases L <;> rfl⟩
  | cons b cs ih =>
    intro cfg L₀ L
    cases hq : cfg.tapes.state with
    | none =>
      have hc : (configR cfg (tapeOfList (L₀ ++ L)) L₀.length).tapes.state = none := by
        simp [configR, hq]
      refine ⟨L₀.length, ?_⟩
      rw [runClosed_halted _ _ _ hc, runClosed_halted _ _ _ hq]
    | some q =>
      rw [runClosed_cons, step_replPTM M b cfg _ _ q hq, tapeOfList_at]
      cases L with
      | nil =>
        obtain ⟨pos, hpos⟩ := ih ((M.withCoin b).step cfg) L₀ []
        refine ⟨pos, ?_⟩
        simpa [mix_nil, runClosed_cons] using hpos
      | cons l L =>
        obtain ⟨pos, hpos⟩ := ih ((M.withCoin l).step cfg) (L₀ ++ [l]) L
        refine ⟨pos, ?_⟩
        simp only [List.head?_cons, Option.getD_some, Option.isSome_some, ite_true, mix,
          runClosed_cons]
        simpa [List.append_assoc] using hpos

/-! ### Laws with fresh fair coins -/

theorem initialConfig_logPTM (M : MultiTapePTM k Bool S) (stop : S → Bool) (x : List Bool) :
    (logPTM M stop).initialConfig x = config (M.initialConfig x) true (tapeOfList []) 0 := by
  apply Config.ext
  · apply Cfg.ext
    · rfl
    · rfl
    · funext i z
      induction i using Fin.lastCases with
      | last => cases z <;> simp [config, MultiTapeMachine.initialConfig, Cfg.init]
      | cast i => simp [config, MultiTapeMachine.initialConfig, Cfg.init]
    · funext i
      induction i using Fin.lastCases with
      | last => simp [config, MultiTapeMachine.initialConfig, Cfg.init]
      | cast i => simp [config, MultiTapeMachine.initialConfig, Cfg.init]
    · rfl
  · funext o; exact o.elim

/-- **Pass 1, fresh coins**: the run of `logPTM` for `T` steps from `cfg` with an empty log is the
run of `M` on uniform coins `cs`, with the log `logRun M stop cs cfg true` on the extra tape. -/
theorem eval_logPTM (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) :
    ProbComp.eval ((logPTM M stop).runClosedConfigFrom T (config cfg true (tapeOfList []) 0)) =
      (BitString.uniformList T).map fun cs =>
        config (M.runClosedConfigFromCoins cs cfg) (logRun M stop cs cfg true).2
          (tapeOfList (logRun M stop cs cfg true).1) (logRun M stop cs cfg true).1.length := by
  rw [eval_runClosedConfigFrom_eq_map_coins]
  congr 1
  funext cs
  have h := run_logPTM M stop cs cfg true []
  simpa using h

/-- Forget the log tape (and the flag) of a configuration of `logPTM`. -/
def projL (c : Config (k + 1) Bool (S × Bool) Empty input) : Config k Bool S Empty input where
  tapes :=
    { state := c.tapes.state.map Prod.fst
      inputPos := c.tapes.inputPos
      workTapes := fun i => c.tapes.workTapes i.castSucc
      workTapePos := fun i => c.tapes.workTapePos i.castSucc
      output := c.tapes.output }
  channels := fun o => o.elim

theorem projL_config (cfg : Config k Bool S Empty input) (on : Bool) (tape : ℤ → Option Bool)
    (pos : ℤ) : projL (config cfg on tape pos) = cfg := by
  apply Config.ext
  · apply Cfg.ext
    · cases h : cfg.tapes.state <;> simp [projL, config, h]
    · rfl
    · funext i; simp [projL, config]
    · funext i; simp [projL, config]
    · rfl
  · funext o; exact o.elim

/-- Forget the log tape of a configuration of `replPTM`. -/
def projR (c : Config (k + 1) Bool S Empty input) : Config k Bool S Empty input where
  tapes :=
    { state := c.tapes.state
      inputPos := c.tapes.inputPos
      workTapes := fun i => c.tapes.workTapes i.castSucc
      workTapePos := fun i => c.tapes.workTapePos i.castSucc
      output := c.tapes.output }
  channels := fun o => o.elim

theorem projR_configR (cfg : Config k Bool S Empty input) (tape : ℤ → Option Bool) (pos : ℤ) :
    projR (configR cfg tape pos) = cfg := by
  apply Config.ext
  · apply Cfg.ext
    · rfl
    · rfl
    · funext i; simp [projR, configR]
    · funext i; simp [projR, configR]
    · rfl
  · funext o; exact o.elim

theorem bind_congr_supp {β γ : Type} (μ : PMF β) {f g : β → PMF γ}
    (h : ∀ b ∈ μ.support, f b = g b) : μ.bind f = μ.bind g := by
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ μ.support
  · rw [h b hb]
  · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]

/-- Uniform coins with a logged prefix substituted: the log, then uniform coins. -/
theorem map_mix_uniformList (L : List Bool) (T : ℕ) (hL : L.length ≤ T) :
    (BitString.uniformList T).map (mix L) =
      (BitString.uniformList (T - L.length)).map (L ++ ·) := by
  conv_lhs => rw [show T = L.length + (T - L.length) by omega, BitString.uniformList_add,
    PMF.map_bind]
  rw [bind_congr_supp _ (g := fun _ => (BitString.uniformList (T - L.length)).map (L ++ ·)),
    PMF.bind_const]
  intro left hleft
  have hl := BitString.length_of_mem_support_uniformList hleft
  rw [PMF.map_comp]
  congr 1
  funext right
  simp only [Function.comp_apply]
  rw [mix_eq L (left ++ right) (by simp; omega), List.drop_append_of_le_length (by omega), ← hl,
    List.drop_length, List.nil_append]

/-- **Pass 2, fresh coins**: from `cfg` with the log `L` (`|L| ≤ T`), the run of `replPTM` for
`T` steps is, forgetting the log tape, the run of `M` on `L` followed by `T - |L|` uniform coins. -/
theorem eval_replPTM (M : MultiTapePTM k Bool S) (T : ℕ) (cfg : Config k Bool S Empty input)
    (L : List Bool) (hL : L.length ≤ T) :
    (ProbComp.eval ((replPTM M).runClosedConfigFrom T (configR cfg (tapeOfList L) 0))).map projR =
      (BitString.uniformList (T - L.length)).map fun cs =>
        M.runClosedConfigFromCoins (L ++ cs) cfg := by
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.map_comp]
  have h : (projR ∘ fun cs => (replPTM M).runClosedConfigFromCoins cs
      (configR cfg (tapeOfList L) 0)) = (fun cs => M.runClosedConfigFromCoins cs cfg) ∘ mix L := by
    funext cs
    obtain ⟨pos, hpos⟩ := run_replPTM M cs cfg [] L
    simp only [Function.comp_apply]
    simp only [List.nil_append, List.length_nil, Nat.cast_zero] at hpos
    rw [hpos, projR_configR]
  rw [h, ← PMF.map_comp, map_mix_uniformList L T hL, PMF.map_comp]
  rfl

/-! ### The two passes together -/

/-- **The two-pass experiment at machine level** (`T` steps each): pass 1 (`logPTM`) from `cfg`
with an empty log; pass 2 (`replPTM`) from `cfg` with pass 1's log tape and fresh coins. The pair
of source configurations (log tapes forgotten). -/
noncomputable def twoPassC (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) :
    PMF (Config k Bool S Empty input × Config k Bool S Empty input) :=
  (ProbComp.eval ((logPTM M stop).runClosedConfigFrom T (config cfg true (tapeOfList []) 0))).bind
    fun c₁ => (ProbComp.eval ((replPTM M).runClosedConfigFrom T
      (configR cfg (c₁.tapes.workTapes (Fin.last k)) 0))).map fun c₂ => (projL c₁, projR c₂)

/-- **The rewinding identity at machine level**: the two passes are two continuations, on
independent uniform coins, from the configuration `M.runClosedConfigFromCoins L cfg` reached on
the logged prefix `L = logRun M stop cs cfg true` of pass 1's coins `cs`. -/
theorem twoPassC_eq (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) :
    twoPassC M stop T cfg =
      (BitString.uniformList T).bind fun cs =>
        (BitString.uniformList (T - (logRun M stop cs cfg true).1.length)).map fun cs' =>
          (M.runClosedConfigFromCoins (cs.drop (logRun M stop cs cfg true).1.length)
              (M.runClosedConfigFromCoins (logRun M stop cs cfg true).1 cfg),
            M.runClosedConfigFromCoins cs'
              (M.runClosedConfigFromCoins (logRun M stop cs cfg true).1 cfg)) := by
  rw [twoPassC, eval_logPTM, PMF.bind_map]
  refine bind_congr_supp _ fun cs hcs => ?_
  have hlen := BitString.length_of_mem_support_uniformList hcs
  set L := (logRun M stop cs cfg true).1 with hLdef
  have hpre : L = cs.take L.length := logRun_prefix M stop cs cfg true
  have hLT : L.length ≤ T := by
    have := congrArg List.length hpre
    rw [List.length_take] at this
    omega
  simp only [Function.comp_apply]
  have htape : (config (M.runClosedConfigFromCoins cs cfg) (logRun M stop cs cfg true).2
      (tapeOfList L) L.length).tapes.workTapes (Fin.last k) = tapeOfList L := by
    simp [config]
  rw [htape, projL_config]
  have h2 := eval_replPTM M T cfg L hLT
  have hsplit : M.runClosedConfigFromCoins cs cfg =
      M.runClosedConfigFromCoins (cs.drop L.length) (M.runClosedConfigFromCoins L cfg) := by
    rw [← runClosed_append]
    conv_lhs => rw [← List.take_append_drop L.length cs]
    rw [← hpre]
  rw [show (fun c₂ => (M.runClosedConfigFromCoins cs cfg, projR c₂)) =
      (fun c => (M.runClosedConfigFromCoins cs cfg, c)) ∘ projR from rfl, ← PMF.map_comp, h2,
    PMF.map_comp, hsplit]
  congr 1
  funext cs'
  simp [runClosed_append]

/-! ### Sizes -/

theorem card_logS [Finite S] : Nat.card (S × Bool) = 2 * Nat.card S := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

theorem size_two_mul_le (s : ℕ) : Nat.size (2 * s) ≤ Nat.size s + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self s
  omega

/-- The description of `logPTM` is at most `12` times that of the source. -/
theorem descLen_ofPTM_logPTM_le [Finite S] (M : MultiTapePTM k Bool S) (stop : S → Bool)
    (T T' : ℕ) :
    (SigabaNeo.Machine.ofPTM (logPTM M stop) T).descLen ≤
      12 * (SigabaNeo.Machine.ofPTM M T').descLen := by
  have hs : 0 < Nat.card S := by
    have : Nonempty S := ⟨M.initial⟩
    exact Nat.card_pos
  simp only [SigabaNeo.Machine.descLen, SigabaNeo.Machine.ofPTM, SigabaNeo.Machine.entryBits,
    card_logS, pow_zero, mul_one, Nat.size_zero, mul_zero, add_zero]
  have h1 := size_two_mul_le (Nat.card S)
  have h2 : 0 < Nat.size (Nat.card S) := Nat.size_pos.mpr hs
  have hb : 4 + 4 * (k + 1) + Nat.size (2 * Nat.card S) ≤ 2 * (4 + 4 * k + Nat.size (Nat.card S)) := by
    omega
  calc 6 * (2 * Nat.card S) * 3 ^ (k + 1) * (4 + 4 * (k + 1) + Nat.size (2 * Nat.card S))
      ≤ 6 * (2 * Nat.card S) * 3 ^ (k + 1) * (2 * (4 + 4 * k + Nat.size (Nat.card S))) :=
        Nat.mul_le_mul_left _ hb
    _ = 12 * (6 * Nat.card S * 3 ^ k * (4 + 4 * k + Nat.size (Nat.card S))) := by ring

/-- The description of `replPTM` is at most `6` times that of the source. -/
theorem descLen_ofPTM_replPTM_le [Finite S] (M : MultiTapePTM k Bool S) (T T' : ℕ) :
    (SigabaNeo.Machine.ofPTM (replPTM M) T).descLen ≤ 6 * (SigabaNeo.Machine.ofPTM M T').descLen := by
  have hs : 0 < Nat.card S := by
    have : Nonempty S := ⟨M.initial⟩
    exact Nat.card_pos
  simp only [SigabaNeo.Machine.descLen, SigabaNeo.Machine.ofPTM, SigabaNeo.Machine.entryBits,
    pow_zero, mul_one, Nat.size_zero, mul_zero, add_zero]
  have h2 : 0 < Nat.size (Nat.card S) := Nat.size_pos.mpr hs
  have hb : 4 + 4 * (k + 1) + Nat.size (Nat.card S) ≤ 2 * (4 + 4 * k + Nat.size (Nat.card S)) := by
    omega
  calc 6 * Nat.card S * 3 ^ (k + 1) * (4 + 4 * (k + 1) + Nat.size (Nat.card S))
      ≤ 6 * Nat.card S * 3 ^ (k + 1) * (2 * (4 + 4 * k + Nat.size (Nat.card S))) :=
        Nat.mul_le_mul_left _ hb
    _ = 6 * (6 * Nat.card S * 3 ^ k * (4 + 4 * k + Nat.size (Nat.card S))) := by ring

end CoinLog
end Foundations
