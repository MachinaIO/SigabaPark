import Definitions.Def_Foundations_OPRFOneMoreQueries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords

/-! # Three-channel receiver machines in the one-more DH experiment (§11.6.3)
Decode only complete second-hash packets and valid group elements; invalid
requests return an empty word without incrementing the challenger counters.
The clock is unfolded one transition at a time, preserving the private coin,
query buffer, answer word and complete tape configuration. -/
namespace Foundations.OPRFOneMoreTapeView
open SigabaNeo Cslib Turing MultiTapeMachine OPRFOneMoreClient ROM
variable {G Y : Type} [DecidableEq G]
structure Codec (G Y : Type) where
  group : G ↪ Word
  parse : Word → Option G
  groupLaw : ∀ g, parse (group g)=some g
  canonical : ∀ w g, parse w=some g → group g=w
  digest : Y → Word

abbrev Request (G : Type) := Sum Word (Sum (Word × G) G)
noncomputable def decode (C : Codec G Y) (o : Fin 3) (w : Word) : Option (Request G) :=
  if o=0 then some (.inl w) else if o=1 then
    match decodeArgs 2 w with
    | some [x,b] => (C.parse b).map fun g => Sum.inr (.inl (x,g))
    | _ => none
  else (C.parse w).map fun g => .inr (.inr g)

def issue (C : Codec G Y) (z : Option (Request G)) (k : Word → Receiver Word G Y) : Receiver Word G Y :=
  match z with
  | none => k []
  | some (.inl x) => .first x (fun g => k (C.group g))
  | some (.inr (.inl (x,v))) => .second x v (fun y => k (C.digest y))
  | some (.inr (.inr v)) => .sender v (fun g => k (C.group g))

noncomputable def replay (C : Codec G Y) (A : Machine 3) {input : Word} :
    ℕ → Config A.tapes Bool (Fin A.states) (Fin 3) input → Receiver Word G Y
  | 0,_ => .done
  | n+1,c =>
    match c.tapes.state with
    | none => .done
    | some j => .coin fun b =>
      match A.machine.tr j c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | .step a y m => replay C A n (c.step a y m)
      | .query o next => issue C (decode C o (c.channels o).queryBuffer)
          (fun w => replay C A n (c.receive o next w))

private theorem more {P : Receiver Word G Y} {n : ℕ} (h : Budget P n) : Budget P (n+1) := by
  induction h with
  | done => exact .done _
  | coin _ ih => exact .coin ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | sender _ ih => exact .sender ih

theorem clock (C : Codec G Y) (A : Machine 3) (n : ℕ) {input : Word}
    (c : Config A.tapes Bool (Fin A.states) (Fin 3) input) : Budget (replay C A n c) n := by
  induction n generalizing c with
  | zero => exact .done _
  | succ n ih =>
    unfold replay
    split
    · exact .done _
    · apply Budget.coin
      intro b
      split
      · exact more (ih _)
      · unfold issue
        split
        · exact more (ih _)
        · exact .first (fun _ => ih _)
        · exact .second (fun _ => ih _)
        · exact .sender (fun _ => ih _)

abbrev Trace (G Y : Type) := Cache Word G Y × ℕ
noncomputable def port (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G)
    (z : Option (Request G)) : StateT (Trace G Y) PMF Word :=
  fun (s,n) => match z with
  | none => PMF.pure ([],s,n)
  | some (.inl x) => (firstLaw U s x).map fun t => (C.group t.1,t.2,n)
  | some (.inr (.inl (x,v))) => (firstLaw U s x).bind fun t => (secondLaw V t.2 x v).map
        fun r => (C.digest r.1,r.2,n)
  | some (.inr (.inr v)) => PMF.pure (C.group (power v),s,n+1)

noncomputable def host (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G)
    (o : Fin 3 × Word) := port C U V power (decode C o.1 o.2)

theorem call_law (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G)
    (z : Option (Request G)) (k : Word → Receiver Word G Y) (s : Cache Word G Y) (n : ℕ) :
    source U V power (issue C z k) s n =
      (port C U V power z (s,n)).bind fun t => source U V power (k t.1) t.2.1 t.2.2 := by
  cases z with
  | none => simp [issue,port]
  | some z =>
    cases z with
    | inl x => simp [issue,source,port,PMF.bind_map,Function.comp_def]
    | inr z => cases z with
      | inl xs => rcases xs with ⟨x,v⟩;simp [issue,source,port,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      | inr v => simp [issue,source,port]

theorem law (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y) (power : G → G)
    (t : ℕ) {input : Word} (c : Config A.tapes Bool (Fin A.states) (Fin 3) input)
    (s : Cache Word G Y) (n : ℕ) :
    (ProbOracleComp.runWith (host C U V power) (A.machine.runOracleConfigFrom t c) (s,n)).map Prod.snd =
      source U V power (replay C A t c) s n := by
  induction t generalizing c s n with
  | zero => simp [replay,source,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom]
  | succ t ih =>
    cases h : c.tapes.state with
    | none => simp [replay,h,source,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom]
    | some j =>
      simp only [replay,h,source,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom,bind_map_left,ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind]
      apply congrArg (PMF.bind _); funext b
      cases a : A.machine.tr j c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | step act y m => exact ih _ _ _
      | query o next =>
        simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,call_law]
        apply congrArg (PMF.bind _)
        funext r; exact ih _ _ _

theorem machine_law (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y)
    (power : G → G) (input : Word) :
    (A.runWith (host C U V power) input ({},0)).map Prod.snd =
      source U V power (replay C A A.time (A.machine.initialConfig input)) {} 0 := by
  rw [Machine.runWith,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,PMF.map_comp]
  exact law ..
/-- The source is the execution of the actual input tape adversary. The target is
the query-level one-more client; its challenge and solve count is bounded by the
tape clock even on malformed or repeated queries. -/
theorem tape_reduction (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y)
    (power : G → G) (input : Word) :
    let P := replay C A A.time (A.machine.initialConfig input)
    (target U V power (compile P {}) {}).map (targetWin power) =
      (A.runWith (host C U V power) input ({},0)).map (fun r => sourceWin power r.2) ∧
    ∀ r ∈ (target U V power (compile P {}) {}).support,
      (∀ z ∈ r.1, z.1 < r.2.challenges.length) ∧ r.2.challenges.length+r.2.solves ≤ A.time := by
  intro P
  constructor
  · rw [win_law,←machine_law C A U V power input,PMF.map_comp]
    rfl
  · intro r hr
    exact ⟨legal _ _ _ _ _ hr,target_cost _ _ _ _ _ (clock ..) _ hr⟩

end Foundations.OPRFOneMoreTapeView
