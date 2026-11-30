import Definitions.Def_Foundations_DistinctECBHybrid

namespace Foundations.DistinctECB.Game
open SigabaNeo Cslib PRFOutputBlocks

abbrev Program (α : Type) := ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) α

noncomputable def handle (n L : ℕ) (b : Bool) (q : Fin 1 × List Bool) : StateT Bool Program (List Bool) :=
  fun done => if done then pure ([],true) else
    match parse n L q.2 with
    | none => pure ([],false)
    | some z => (fun c => (c,true)) <$> queries (points (select z b))

def sample (n : ℕ) : StateT Bool Program (Fin (n+1)) := fun done =>
  (fun a => (a,done)) <$> ProbOracleComp.sample (ProbComp.unifFin n)

noncomputable def translate {α : Type} (n L : ℕ) (b : Bool) (P : Program α) :
    StateT Bool Program α := OracleComp.interpret (OracleComp.sumHandler sample (handle n L b)) P

theorem translate_sample {α : Type} (n L : ℕ) (b done : Bool) (j : ℕ)
    (cont : Fin (j+1) → Program α) :
    translate n L b (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont) done =
      (ProbOracleComp.sample (ProbComp.unifFin j) >>= fun x => translate n L b (cont x) done) := by
  simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
    OracleComp.interpret_query]
  change (((fun a => (a,done)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) >>= _) = _
  rw [bind_map_left]
  rfl

theorem translate_query {α : Type} (n L : ℕ) (b done : Bool) (q : Fin 1 × List Bool)
    (cont : List Bool → Program α) :
    translate n L b (ProbOracleComp.query q >>= cont) done =
      (handle n L b q done >>= fun a => translate n L b (cont a.1) a.2) := by
  simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_query]
  rfl

theorem translate_run {α : Type} (p : BlockCipher.Params) (L : ℕ) (b : Bool)
    (f : List Bool → PMF (List Bool)) (P : Program α) (done : Bool) :
    ProbOracleComp.runWith (PRF.evalOracle p.blockLen f) (translate p.blockLen L b P done) () =
      (ProbOracleComp.runWith (oracle (n := p.blockLen) L (fun z d =>
        collect (PRPSwitch.prfParams 0 p.keyLen p.blockLen) f (points (select z d))) b) P done).map (·,()) := by
  induction P using ProbOracleComp.induction generalizing done with
  | pure a =>
    change ProbOracleComp.runWith _ (pure (a,done)) () = _
    simp [PMF.pure_map]
  | sample_bind n cont ih =>
    rw [translate_sample,ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply congrArg _
    funext x
    exact ih x done
  | query_bind q cont ih =>
    rw [translate_query,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.map_bind]
    cases done
    · cases h : parse p.blockLen L q.2 with
      | none => simpa [handle,oracle,h] using ih [] false
      | some z =>
        have hq := queries_run (PRPSwitch.prfParams 0 p.keyLen p.blockLen) f (points (select z b))
        change ProbOracleComp.runWith (PRF.evalOracle p.blockLen f) (queries _) () = _ at hq
        simp only [handle,oracle,h,Bool.false_eq_true,ite_false,ProbOracleComp.runWith_map,hq,
          PMF.bind_map,PMF.map_bind,Function.comp_def]
        apply congrArg _
        funext y
        exact ih y true
    · simpa [handle,oracle] using ih [] true

end Foundations.DistinctECB.Game
