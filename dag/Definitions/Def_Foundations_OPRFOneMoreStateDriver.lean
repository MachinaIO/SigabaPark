import Definitions.Def_Foundations_OPRFOneMoreBankScore

/-! # Stateful execution of the one-more receiver (§11.6.3)
The real receiver tape runs with a cache and a private queue of prefetched
tickets. Malformed requests preserve the queue, cache and challenger ledger.
The winning bit is read from the driver's actual final state. -/
namespace Foundations.OPRFOneMoreStateDriver
open SigabaNeo Cslib Turing MultiTapeMachine ROM OPRFOneMoreClient OPRFOneMoreTapeView
open OPRFOneMorePreload OPRFOneMoreBankScore OPRFOneMoreNativePorts
variable {G Y : Type} [DecidableEq G]
local instance : BEq Word := instBEqOfDecidableEq
abbrev Private (G Y : Type) := Cache Word G Y × List G × Ledger G

def take (fallback : G) (x : Word) (s : Private G Y) : G × Private G Y :=
  match s.1.first.lookup x with
  | some g => (g,s)
  | none => let g := s.2.1.headD fallback
            (g,putFirst s.1 x g,s.2.1.tail,s.2.2)

def finish (s : Private G Y) := (pairs s.1,s.2.2)

noncomputable def port (C : Codec G Y) (V : PMF Y) (power : G → G) (fallback : G)
    (z : Option (Request G)) (s : Private G Y) : PMF (Word × Private G Y) :=
  match z with
  | none => PMF.pure ([],s)
  | some (.inl x) => let r := take fallback x s; PMF.pure (C.group r.1,r.2)
  | some (.inr (.inl (x,g))) => let r := (take fallback x s).2
    (secondLaw V r.1 x g).map fun y => (C.digest y.1,y.2,r.2)
  | some (.inr (.inr g)) => PMF.pure (C.group (power g),s.1,s.2.1,{s.2.2 with solves:=s.2.2.solves+1})

noncomputable def host (C : Codec G Y) (V : PMF Y) (power : G → G) (fallback : G) (q : Fin 3 × Word) :=
  port C V power fallback (decode C q.1 q.2)

noncomputable def execute (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (P : Receiver Word G Y) (s : Private G Y) :=
  target U V power (drain fallback (compile P s.1) s.2.1) s.2.2

private theorem second (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G) (C : Codec G Y)
    (k : Word → Receiver Word G Y) (x : Word) (v : G) (s : Private G Y) :
    target U V power (drain fallback (withSecond s.1 x v (fun y a => compile (k (C.digest y)) a)) s.2.1) s.2.2 =
    (secondLaw V s.1 x v).bind fun z => execute U V power fallback (k (C.digest z.1)) (z.2,s.2) := by
  unfold withSecond secondLaw
  cases e : s.1.second.lookup (x,v) <;> simp [withSecond,secondLaw,e,drain,target,execute,PMF.bind_map,Function.comp_def]

theorem call (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G) (C : Codec G Y)
    (k : Word → Receiver Word G Y) (z : Option (Request G)) (s : Private G Y) :
    execute U V power fallback (issue C z k) s =
      (port C V power fallback z s).bind fun r => execute U V power fallback (k r.1) r.2 := by
  rcases s with ⟨st,bank,l⟩
  rcases z with _|x|x
  · simp [issue,port]
  · rename_i x
    simp only [issue,execute,compile,port,take,withFirst]
    cases hit : st.first.lookup x <;> cases bank <;> simp [issue,execute,compile,withFirst,port,take,hit,drain]
  · cases x with
    | inl z =>
      rcases z with ⟨x,g⟩
      simp only [issue,execute,compile,port,take,withFirst]
      cases hit : st.first.lookup x <;> cases bank <;>
        simp only [issue,execute,compile,withFirst,hit,port,take,drain,List.headD,List.tail,PMF.bind_map,Function.comp_apply] <;>
        exact second U V power fallback C k x g (_,_,l)
    | inr v => simp [issue,port,execute,compile,drain,target]

theorem replayLaw (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (t : ℕ) {input : Word} (c : Config A.tapes Bool (Fin A.states) (Fin 3) input) (s : Private G Y) :
    (ProbOracleComp.runWith (host C V power fallback) (A.machine.runOracleConfigFrom t c) s).map (fun r => finish r.2) =
      execute U V power fallback (replay C A t c) s := by
  induction t generalizing c s with
  | zero => simp [replay,execute,compile,drain,target,finish,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom]
  | succ t ih =>
    cases h : c.tapes.state with
    | none => simp [replay,h,execute,compile,drain,target,finish,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom]
    | some j =>
      simp only [replay,h,MultiTapePTM.runOracleConfigFrom,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,bind_map_left,
        ProbOracleComp.runWith_sample_bind,ProbComp.eval_uniform,PMF.map_bind]
      change _ = (Cslib.Probability.PMF.uniformOfFintype Bool).bind _
      apply congrArg (PMF.bind _);funext b
      dsimp only
      cases a : A.machine.tr j c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | step act y m => exact ih _ _
      | query o next =>
        change _ = execute U V power fallback (issue C (decode C o (c.channels o).queryBuffer) (fun w => replay C A t (c.receive o next w))) s
        simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind,call]
        apply congrArg (PMF.bind _);funext r;exact ih _ _

theorem session (C : Codec G Y) (A : Machine 3) (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (x : Word) (s : Private G Y) :
    (A.runWith (host C V power fallback) x s).map (fun r => finish r.2) =
      execute U V power fallback (replay C A A.time (A.machine.initialConfig x)) s := by
  rw [Machine.runWith,MultiTapePTM.runOracle_eq_map,ProbOracleComp.runWith_map,PMF.map_comp]
  exact replayLaw ..

theorem win (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (L : ℕ) (width : ∀ g,(C.group g).length≤L) (A : Machine 3) (x : Word) :
    (((OPRFOneMoreBankTape.machine A.time L).runWith (oracle C U power) (unary A.time) {}).bind
      fun r => (A.runWith (host C V power fallback) x ({},tickets C A.time r.1,r.2)).map (fun z => targetWin power (finish z.2))) =
      (A.runWith (OPRFOneMoreTapeView.host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  refine Eq.trans ?_ (OPRFOneMoreBankScore.game C U V power fallback L width A x)
  apply congrArg (PMF.bind _);funext r
  have eq := congrArg (PMF.map (targetWin power)) (session C A U V power fallback x ({},tickets C A.time r.1,r.2))
  simpa only [PMF.map_comp,Function.comp_def,execute] using eq

end Foundations.OPRFOneMoreStateDriver
