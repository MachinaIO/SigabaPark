import Definitions.Def_Foundations_FDHNativeGeneratedGame

/-! # The dynamic TDF pivot as a single stateful two-port game
The oracle carries its remaining countdown, selected message and shared root
cache across adaptive signing, hashing and the final verification call. Its
runtime image supplies the response at the selected fresh query. -/
namespace Foundations.FDHDynamicSlot
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptivePivot FDHTargetEmbedding
inductive Phase where
  | waiting (j : ℕ)
  | planted (m : Word)
  | failed
deriving DecidableEq
abbrev Store := Phase × State
def tag {α : Type} (p : Phase) (r : α × State) := (r.1,p,r.2)
noncomputable def host (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (y : Word)
    (q : Fin 2 × Word) (s : Store) : PMF (Word × Store) :=
  match s.1 with
  | .failed => PMF.pure ([],s)
  | .planted m => (handler h allowed f m y [] q s.2).map (tag (.planted m))
  | .waiting (j+1) => (simulated h allowed f q s.2).map (tag (.waiting j))
  | .waiting 0 => if usable h q s.2 then PMF.pure (y,.planted q.2,record true s.2 q.2)
    else PMF.pure ([],.failed,s.2)

noncomputable def score {α : Type} (accept : Word → α → Bool) (r : α × Store) :=
  match r.2.1 with
  | .planted m => unsignedScore m (accept m) (r.1,r.2.2)
  | _ => false

theorem planted {α : Type} (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y m : Word)
    (C : Client α) (s : State) :
    ProbOracleComp.runWith (host h allow f y) C (.planted m,s) =
      (ProbOracleComp.runWith (handler h allow f m y []) C s).map (tag (.planted m)) := by
  symm
  apply ProbOracleComp.runWith_map_state (handler h allow f m y []) (host h allow f y)
    (fun st => (Phase.planted m,st))
  intro q st
  rfl

theorem failed {α : Type} (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (C : Client α) (s : State) (accept : Word → α → Bool) :
    (ProbOracleComp.runWith (host h allow f y) C (.failed,s)).map (score accept)=PMF.pure false := by
  have eq : (ProbOracleComp.runWith (host h allow f y) C (.failed,s)) =
      (ProbOracleComp.runWith (fun (_ : Fin 2 × Word) (t : State) => PMF.pure (([]:Word),t)) C s).map (tag .failed) := by
    symm
    apply ProbOracleComp.runWith_map_state _ _ (fun st => (Phase.failed,st))
    intro q st
    simp [host,PMF.pure_map,Prod.map]
  rw [eq,PMF.map_comp]
  exact PMF.map_const ..

theorem replay {α : Type} (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (y : Word)
    (accept : Word → α → Bool) (C : Client α) (j : ℕ) (s : State) :
    (ProbOracleComp.runWith (host h allow f y) C (.waiting j,s)).map (score accept) =
      atSlot h allow f accept (some y) C j s := by
  induction C generalizing j s with
  | pure v => simp [ProbOracleComp.runWith_pure,PMF.pure_map,score,atSlot]
  | liftBind q k ih =>
    cases q with
    | inl b =>
      change (((ProbComp.unifOracle b).map (fun z => (z,Phase.waiting j,s))).bind _).map _=_
      simp only [PMF.bind_map,PMF.map_bind,Function.comp_apply,atSlot]
      exact congrArg (PMF.bind _) (funext fun z => ih z j s)
    | inr q =>
      change ((host h allow f y q (.waiting j,s)).bind _).map _=_
      cases j with
      | succ j =>
        simp only [host,PMF.bind_map,PMF.map_bind,Function.comp_apply,tag,atSlot]
        exact congrArg (PMF.bind _) (funext fun z => ih z.1 j z.2)
      | zero =>
        by_cases ok : usable h q s
        · simp only [host,atSlot,if_pos ok,PMF.pure_bind]
          change (ProbOracleComp.runWith (host h allow f y) (k y) (.planted q.2,record true s q.2)).map _=_
          rw [planted,PMF.map_comp];rfl
        · simp only [host,atSlot,if_neg ok,PMF.pure_bind]
          exact failed .. 
end Foundations.FDHDynamicSlot
