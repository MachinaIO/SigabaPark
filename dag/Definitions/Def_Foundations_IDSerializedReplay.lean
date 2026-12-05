/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.WithOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Embed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.Linarith
import Definitions.Def_Foundations_IDPairLoader
/-! # Replay from two serialized words
The preparation and sequencing proof specializes the CslibFrontier saved-coin controller to an explicit two-frame decoder. -/
namespace Foundations.IDSerializedReplay
open Turing MultiTapePTM MultiTapePTM.ReplayWithOracle

open Cslib MultiTapeTM MultiTapeMachine

variable {k r : ℕ} {State PrepareState Oracle : Type}

private noncomputable def prepareInput (prepare : MultiTapeTM (r + 2) Bool PrepareState) :
    MultiTapeTM (k + r + 3) Bool (PrepareState ⊕ MarkWorkState) :=
  (prepare.extendTapes (ReplayInput.prepareTapes k r)).seq
    (markFlag (k + r + 1) (some true))

noncomputable def compile (machine : MultiTapePTM k Bool State Oracle)
    (prepare : MultiTapeTM (r + 2) Bool PrepareState) :
    MultiTapePTM (k + r + 3) Bool ((PrepareState ⊕ MarkWorkState) ⊕ Control State) Oracle :=
  (ofDeterministic (prepareInput prepare)).seq
    (machine.extendTapes (Fin.castAddEmb r)).replayWithOracle.inputFromTape

private theorem runFrom_prepareInput (prepare : MultiTapeTM (r + 2) Bool PrepareState)
    (coins input outer : List Bool) (t s : ℕ)
    (h : TransformsTapes prepare (fun inp ws => inp = outer ∧ ws = fun _ => [])
      (fun _ _ ws' emitted =>
        ws' = Fin.append (fun _ : Fin r => []) ![coins, input] ∧ emitted = []) t s) :
    (prepareInput (k := k) prepare).runFrom ((prepareInput prepare).initCfg outer) (t + 2) =
      inCfg true (ReplayInput.initial k r coins input (Q := PrepareState ⊕ MarkWorkState) none)
        outer := by
  have hp := ReplayInput.runFrom_prepare (k := k) prepare coins input outer t s h
  have hm := ReplayInput.runFrom_mark (k := k) (r := r) coins input outer
  have hs := runFrom_seq (tm₁ := markFlag (k + r + 1) (some true)) hp rfl
    (by simpa [Cfg.withState, wordsCfg, markFlag, q₀_ofTr] using hm) rfl
  simpa [prepareInput, initCfg_eq_wordsCfg, wordsCfg, Cfg.mapState, MultiTapeTM.seq,
    MultiTapeTM.combine, q₀_ofTr, inCfg, ReplayInput.initial] using hs

private def ready (coins input outer : List Bool) :
    Config (k + r + 3) Bool (PrepareState ⊕ MarkWorkState) Oracle outer where
  tapes := inCfg true (ReplayInput.initial k r coins input none) outer

private theorem start_ready (machine : MultiTapePTM k Bool State Oracle)
    (coins input outer : List Bool) :
    MultiTapeMachine.Sequential.start
      (machine.extendTapes (Fin.castAddEmb r)).replayWithOracle.inputFromTape
      (ready (PrepareState := PrepareState) coins input outer) =
      InputFromTape.config true
        (AuxiliaryTape.config ((machine.extendTapes (Fin.castAddEmb r)).initialConfig input)
          (tapeOfList coins) 0 none) outer 1 := by
  have htapes : (fun i : Fin (k + r + 1) =>
      tapeOfList (Fin.snoc (α := fun _ => List Bool)
        (fun _ : Fin (k + r) => []) coins i)) =
      Fin.lastCases (tapeOfList coins) (fun _ _ => none) := by
    funext i
    induction i using Fin.lastCases <;> simp
  have hpositions : (fun i : Fin (k + r + 1) =>
      Fin.lastCases (motive := fun _ => ℤ) 0 (fun _ => 0) i) = (fun _ => (0 : ℤ)) := by
    funext i
    induction i using Fin.lastCases <;> simp
  refine Config.ext ?_ rfl
  simp [ready, MultiTapeMachine.Sequential.start, InputFromTape.config, AuxiliaryTape.config,
    ReplayInput.initial, wordsCfg, initialConfig, Cfg.init, inCfg, Cfg.withState,
    replayWithOracle, MultiTapePTM.inputFromTape, MultiTapeMachine.inputFromTape, htapes, hpositions]

private def finish {input : List Bool} (cfg : Config k Bool State Oracle input)
    (coins outer : List Bool) : Config (k + 3) Bool (Control State) Oracle outer :=
  InputFromTape.config true (AuxiliaryTape.stopped cfg (tapeOfList coins) coins.length) outer 1

private theorem run_interpret_input [DecidableEq Oracle]
    {Query Store : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool State Oracle)
    (coin : OracleComp spec Bool) (query : Oracle → List Bool → OracleComp spec (List Bool))
    (oracle : (q : Query) → StateT Store PMF (spec q)) (coinLaw : PMF Bool)
    (hcoin : ∀ s, (OracleComp.interpret oracle coin).run s = coinLaw.map (fun bit => (bit, s)))
    (coins input outer : List Bool) (padding : ℕ) (s : Store) :
    (OracleComp.interpret oracle (machine.replayWithOracle.inputFromTape.runConfigFrom coin query
      (2 * coins.length + 1 + padding) (InputFromTape.config true
        (AuxiliaryTape.config (machine.initialConfig input) (tapeOfList coins) 0 none)
        outer 1))).run s =
      ((OracleComp.interpret oracle
        (machine.runConfigFromCoins query coins (machine.initialConfig input))).run s).map
        (fun (final, s') => (finish final coins outer, s')) := by
  have hrun := run_coins_add machine query (machine.initialConfig input) coins
    (tapeOfList coins) 0 padding (fun i _ => by simp [tapeOfList_ofNat])
    (by simp [tapeOfList_ofNat])
  simp only [zero_add] at hrun
  rw [MultiTapePTM.runConfigFrom_inputFromTape, OracleComp.interpret_map, StateT.run_map,
    run_interpret_coin_independent machine coin query oracle coinLaw hcoin, hrun,
    OracleComp.interpret_map, StateT.run_map]
  simp only [PMF.monad_map_eq_map, PMF.map_comp]
  rfl

private def compiledFinish {input : List Bool} (cfg : Config k Bool State Oracle input)
    (coins outer : List Bool) :
    Config (k + r + 3) Bool ((PrepareState ⊕ MarkWorkState) ⊕ Control State) Oracle outer :=
  MultiTapeMachine.Sequential.right
    (finish (cfg.embed (Fin.castAddEmb r) (fun _ _ => none) (fun _ => 0)) coins outer)

private theorem run_interpret_compile [DecidableEq Oracle]
    {Query Store : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool State Oracle)
    (prepare : MultiTapeTM (r + 2) Bool PrepareState)
    (coin : OracleComp spec Bool) (query : Oracle → List Bool → OracleComp spec (List Bool))
    (oracle : (q : Query) → StateT Store PMF (spec q)) (coinLaw : PMF Bool)
    (hcoin : ∀ s, (OracleComp.interpret oracle coin).run s = coinLaw.map (fun bit => (bit, s)))
    (coins input outer : List Bool) (time space padding : ℕ) (store : Store)
    (hprepare : TransformsTapes prepare (fun inp ws => inp = outer ∧ ws = fun _ => [])
      (fun _ _ ws' emitted =>
        ws' = Fin.append (fun _ : Fin r => []) ![coins, input] ∧ emitted = []) time space) :
    (OracleComp.interpret oracle ((compile machine prepare).runConfigFrom coin query
      (time + 2 + (2 * coins.length + 1 + padding))
      ((compile machine prepare).initialConfig outer))).run store =
      ((OracleComp.interpret oracle
        (machine.runConfigFromCoins query coins (machine.initialConfig input))).run store).map
        (fun (final, s') => (compiledFinish final coins outer, s')) := by
  let source := machine.extendTapes (Fin.castAddEmb r)
  let first : MultiTapePTM (k + r + 3) Bool (PrepareState ⊕ MarkWorkState) Oracle :=
    ofDeterministic (prepareInput prepare)
  have hfirst : (OracleComp.interpret oracle
      (first.runConfigFrom coin query (time + 2) (first.initialConfig outer))).run store =
      PMF.pure (ready coins input outer, store) := by
    rw [run_interpret_runConfigFrom_ofDeterministic (prepareInput prepare)
      coin query oracle coinLaw hcoin]
    change PMF.pure ({ first.initialConfig outer with
      tapes := (prepareInput prepare).runFrom
        ((prepareInput prepare).initCfg outer) (time + 2) }, store) = _
    rw [runFrom_prepareInput prepare coins input outer time space hprepare]
    rfl
  have hsecond := run_interpret_input source coin query oracle coinLaw hcoin
    coins input outer padding store
  simp only [MultiTapePTM.runConfigFrom] at hsecond
  have hseq := MultiTapeMachine.run_interpret_runConfigFrom_seq_pure first
    source.replayWithOracle.inputFromTape
    (fun choices => choices <$> coin) (fun _ _ => by rw [Functor.map_map]; rfl) query oracle
    (first.initialConfig outer) (ready coins input outer) (time + 2)
    (2 * coins.length + 1 + padding) store hfirst rfl (by
      intro final hfinal
      rw [start_ready, hsecond] at hfinal
      obtain ⟨⟨cfg, state⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
      exact (congrArg (fun result => result.1.tapes.state) heq).symm)
  change (OracleComp.interpret oracle
    ((compile machine prepare).runConfigFrom coin query _ _)).run store = _ at hseq
  rw [start_ready, hsecond] at hseq
  simp only [source, MultiTapeMachine.initialConfig_extendTapes, runConfigFromCoins_embed,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.map_comp] at hseq
  exact hseq


noncomputable def table (machine : MultiTapePTM k Bool State Oracle) :=
  compile (r:=0) machine IDPairLoader.loader

theorem execution [DecidableEq Oracle] {Query Store : Type} {spec : OracleSpec Query}
    (machine : MultiTapePTM k Bool State Oracle)
    (coin : OracleComp spec Bool) (query : Oracle → List Bool → OracleComp spec (List Bool))
    (oracle : (q : Query) → StateT Store PMF (spec q)) (coinLaw : PMF Bool)
    (hcoin : ∀ s, (OracleComp.interpret oracle coin).run s = coinLaw.map (fun bit => (bit,s)))
    (b x : List Bool) (clock : ℕ) (large : 10*((IDPairLoader.outer b x).length+1)+2+2*b.length+1≤clock)
    (store : Store) :
    (OracleComp.interpret oracle ((table machine).run coin query clock (IDPairLoader.outer b x))).run store =
      (OracleComp.interpret oracle (machine.runCoins query b x)).run store ∧
    ∀ result ∈ ((OracleComp.interpret oracle ((table machine).runConfigFrom coin query clock
      ((table machine).initialConfig (IDPairLoader.outer b x)))).run store).support,
      result.1.tapes.state=none := by
  let t := 10*((IDPairLoader.outer b x).length+1)
  let pad := clock-(t+2+2*b.length+1)
  have eq : t+2+(2*b.length+1+pad)=clock := by dsimp [pad,t];omega
  have hrun := run_interpret_compile (r:=0) machine IDPairLoader.loader coin query oracle coinLaw hcoin
    b x (IDPairLoader.outer b x) t t pad store (IDPairLoader.prepares b x)
  rw [eq] at hrun
  unfold table
  constructor
  · have hout := congrArg (PMF.map (fun result => (result.1.tapes.output, result.2))) hrun
    simpa only [MultiTapePTM.run, MultiTapePTM.runFrom, runCoins, runFromCoins, OracleComp.interpret_map, StateT.run_map,
      PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def, compiledFinish,
      MultiTapeMachine.Sequential.right, Cfg.mapState, finish, InputFromTape.config_output,
      AuxiliaryTape.stopped_output, Config.embed_output] using hout
  · intro result hresult
    rw [hrun] at hresult
    obtain ⟨⟨cfg, state⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hresult
    exact (congrArg (fun result => result.1.tapes.state) heq).symm

end Foundations.IDSerializedReplay
