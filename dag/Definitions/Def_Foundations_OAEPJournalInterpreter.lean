import Definitions.Def_Foundations_OAEPBoundedEager
/-! Thread the replay journal through an adaptive client's private and public
hash calls. Completing the bounded table preserves the journal as well as
the client output, including on a path with oversized hash requests. -/
namespace Foundations.OAEPJournalInterpreter
open Cslib SigabaNeo ROM
abbrev Raw := Bool × Word
abbrev Script (α : Type) := ProbOracleComp (fun _ : Raw => Word) α
abbrev ETable (p : Params) := OAEPBoundedEager.Key p.maxInput → Fin p.outLen → Bool
def raw (p : Params) (t : ETable p) (q : Word) : Word :=
  if h : q.length≤p.maxInput then List.ofFn (t (OAEPBoundedEager.key _ q h)) else []
noncomputable def eager {α : Type} (p : Params) (t : ETable p) (P : Script α) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
    (fun q : Raw => PMF.pure (raw p t q.2))) P

noncomputable def lazyRun {α : Type} (p : Params) (P : Script α) :=
  ProbOracleComp.runWith (fun q : Raw => ROM.hash p q.1 q.2) P

theorem completion {α : Type} (p : Params) (P : Script α) :
    ((lazyRun p P empty).map Prod.fst) =
    (Probability.PMF.pi (fun _ : OAEPBoundedEager.Key p.maxInput =>
      Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind (fun t => eager p t P) := by
  rw [lazyRun,OAEPBoundedEager.exact_game]
  apply Probability.PMF.bind_congr_on_support;intro t _
  rw [ProbOracleComp.interpret_simulate]
  unfold eager
  congr 2;funext q
  unfold OAEPBoundedEager.call raw
  split <;> simp [ProbOracleComp.query,OracleComp.sumHandler]

variable {I S α : Type}
def compile (svc : I → S → Script (Word × S))
    (P : ProbOracleComp (fun _ : I => Word) α) (s : S) : Script (α × S) :=
  (OracleComp.interpret (m := StateT S Script) (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) svc) P) s

def pack {T : Type} (x : (α × S) × T) := (x.1.1,x.1.2,x.2)
noncomputable def layered (p : Params) (svc : I → S → Script (Word × S)) (i : I)
    (z : S × ROM.State) := (lazyRun p (svc i z.1) z.2).map pack

theorem run_lazy (p : Params) (svc : I → S → Script (Word × S))
    (P : ProbOracleComp (fun _ : I => Word) α) (s : S) (st : ROM.State) :
    (lazyRun p (compile svc P s) st).map pack =
      ProbOracleComp.runWith (layered p svc) P (s,st) := by
  induction P using ProbOracleComp.induction generalizing s st with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure (a,s)) st).map pack=PMF.pure (a,s,st)
    rw [ProbOracleComp.runWith_pure,PMF.pure_map];rfl
  | sample_bind n k ih =>
    simp only [compile,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,
      OracleComp.sumHandler,StateT.bind,StateT.lift,bind,pure] at *
    change (lazyRun p (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) st).map pack = _
    rw [lazyRun,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    change _=ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) _
    rw [ProbOracleComp.runWith_sample_bind]
    apply Probability.PMF.bind_congr_on_support;intro i _;exact ih i _ _
  | query_bind q k ih =>
    simp only [compile,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler,StateT.bind] at *
    change (lazyRun p ((svc q s) >>= _) st).map pack=_
    rw [lazyRun,ProbOracleComp.runWith_bind,PMF.map_bind]
    change _=ProbOracleComp.runWith _ (ProbOracleComp.query (spec := fun _ : I => Word) q >>= k) _
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,layered,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support;intro z _;exact ih z.1.1 z.1.2 z.2

theorem run_eager (p : Params) (t : ETable p) (svc : I → S → Script (Word × S))
    (P : ProbOracleComp (fun _ : I => Word) α) (s : S) :
    eager p t (compile svc P s)=ProbOracleComp.runWith (fun i s => eager p t (svc i s)) P s := by
  induction P using ProbOracleComp.induction generalizing s with
  | pure a => rfl
  | sample_bind n k ih =>
    simp only [compile,OracleComp.interpret_bind,ProbOracleComp.sample_unifFin,OracleComp.interpret_query,
      OracleComp.sumHandler,StateT.bind,StateT.lift,bind,pure] at *
    change eager p t (ProbOracleComp.sample (ProbComp.unifFin n) >>= _)=_
    simp only [eager,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
      OracleComp.interpret_query]
    change _=ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) _
    rw [ProbOracleComp.runWith_sample_bind]
    simp only [Probability.PMF.monad_bind_eq_bind,ProbComp.unifFin,ProbComp.eval,OracleComp.interpret_query,pure_bind]
    apply Probability.PMF.bind_congr_on_support;intro i _;exact ih i _
  | query_bind q k ih =>
    simp only [compile,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler,StateT.bind] at *
    change eager p t ((svc q s) >>= _)=_
    simp only [eager,OracleComp.interpret_bind]
    change _=ProbOracleComp.runWith _ (ProbOracleComp.query (spec := fun _ : I => Word) q >>= k) _
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    apply Probability.PMF.bind_congr_on_support;intro z _;exact ih z.1 z.2

theorem adaptive (p : Params) (svc : I → S → Script (Word × S))
    (P : ProbOracleComp (fun _ : I => Word) α) (s : S) :
    (ProbOracleComp.runWith (layered p svc) P (s,empty)).map (fun z => (z.1,z.2.1)) =
      (Probability.PMF.pi (fun _ : OAEPBoundedEager.Key p.maxInput =>
        Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind
      (fun t => ProbOracleComp.runWith (fun i s => eager p t (svc i s)) P s) := by
  rw [←run_lazy,PMF.map_comp]
  change (lazyRun p (compile svc P s) empty).map Prod.fst=_
  rw [completion];simp only [run_eager]
end Foundations.OAEPJournalInterpreter
