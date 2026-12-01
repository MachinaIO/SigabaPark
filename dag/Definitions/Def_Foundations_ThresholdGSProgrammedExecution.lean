import Definitions.Def_Foundations_ThresholdGSSharedStrong

/-! # Interpreting all threshold GS calls in a single programmable environment

Flatten the proof client's blacklist and the proof simulator's private state.
The equality retains both the client's terminal value and both final states
after arbitrary adaptive public, encryption and decryption requests. -/
namespace Foundations.ThresholdGSProgrammedExecution
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSProgrammedShares ThresholdElGamalFull
open ThresholdGSSharedStrong ROMProofQueryGame
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] {S : Type}

abbrev Handler (q : ℕ) (G S : Type) := PQuery q G → StateT S PMF Word
def assoc {α : Type} (r : (α × Finset Word) × S) := (r.1.1,r.1.2,r.2)

noncomputable def flatten (E : Handler q G S) (I : Suite G q) (g pk : G) (bit : Bool)
    (sk : Fin N → ZMod q) (z : Query G) (st : Store S) :=
  (ProbOracleComp.runWith E (clientPort I g pk bit sk z st.1) st.2).map assoc

theorem play_law {α : Type} (E : Handler q G S) (I : Suite G q) (g pk : G) (bit : Bool)
    (sk : Fin N → ZMod q) (A : ProbOracleComp (Repl G (Reports G)) α) (ban : Finset Word) (s : S) :
    (ProbOracleComp.runWith E (play I g pk bit sk A ban) s).map assoc =
    ProbOracleComp.runWith (flatten E I g pk bit sk) A (ban,s) := by
  induction A using ProbOracleComp.induction generalizing ban s with
  | pure x =>
    change (ProbOracleComp.runWith E (pure (x,ban)) s).map assoc=_
    simp [assoc]
  | sample_bind n k ih =>
    change (ProbOracleComp.runWith E (((ProbOracleComp.sample (ProbComp.unifFin n) : Client q G _) >>=
      fun a => pure (a,ban)) >>= fun z => play I g pk bit sk (k z.1) z.2) s).map assoc = _
    simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind z k ih =>
    change (ProbOracleComp.runWith E (clientPort I g pk bit sk z ban >>= fun a =>
      play I g pk bit sk (k a.1) a.2) s).map assoc = _
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    simp only [flatten,PMF.map_bind,PMF.bind_map,Function.comp_def,assoc,ih]

noncomputable def typed (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (issue H : Word → StateT S PMF Word) : Handler q G S :=
  fun z => ProbOracleComp.runWith
    (hashProofPort (ThresholdGSPrintedRelation.cipherRelation desc exp code g) (fun _ => issue) H)
    (send exp code z)

private theorem public_run {α : Type} (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (g : G)
    (issue H : Word → StateT S PMF Word) (P : Hash α) (s : S) :
    ProbOracleComp.runWith (typed desc exp code g issue H) (publicCall P) s = ProbOracleComp.runWith H P s := by
  unfold publicCall
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext w t
  rw [ProbOracleComp.runWith_query,typed,send,ProbOracleComp.runWith_query]
  rfl

theorem port (desc : Word) (exp : ZMod q ↪ Word) (code : G ↪ Word) (I : Suite G q)
    (issue H : Word → StateT S PMF Word) (g pk : G) (bit : Bool) (sk : Fin N → ZMod q)
    (decrypt : G → G) (z : Query G) (st : Store S) :
    flatten (typed desc exp code g issue H) I g pk bit sk z st =
      expand (ordinary I H g pk bit decrypt) (fun v _ => ThresholdGSProgrammedReconstruction.answers
        code issue v (fun i => power g (sk i)) (fun i => power v (sk i))) z st := by
  rcases st with ⟨ban,s⟩
  let E := typed desc exp code g issue H
  have pub {α : Type} (P : Hash α) (t : S) := public_run desc exp code g issue H P t
  have reports (v : G) (t : S) : ProbOracleComp.runWith E (calls g v sk) t =
      ThresholdGSProgrammedReconstruction.answers code issue v (fun i => power g (sk i)) (fun i => power v (sk i)) t := by
    have eq := congrFun (vector desc exp code g v sk (fun _ => issue) H) t
    rw [serialize,ProbOracleComp.runWith_simulate] at eq
    exact eq
  cases z with
  | inl w =>
    simp [flatten,clientPort,typed,send,expand,ordinary,hashProofPort,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,PMF.map_bind,← PMF.bind_pure_comp,assoc,Function.comp_def] <;> rfl
  | inr z => cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      by_cases good : m.length=m'.length <;>
        simp [flatten,clientPort,expand,ordinary,good,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
          public_run,PMF.map_bind,←PMF.bind_pure_comp,assoc,Function.comp_def] <;> rfl
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      by_cases bad : d∈ban
      · simp [flatten,clientPort,expand,ordinary,bad,ProbOracleComp.runWith_pure,assoc]
      · simp only [flatten,clientPort,expand,ordinary,bad,ite_false,ProbOracleComp.runWith_bind,PMF.map_bind,
          PMF.bind_map,public_run,Function.comp_def]
        apply congrArg (PMF.bind _)
        funext out
        rcases out with ⟨ok,t⟩
        cases ok <;> simp [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.map_bind,
          ←PMF.bind_pure_comp,assoc,show typed desc exp code g issue H=E from rfl,reports,Function.comp_def]

end Foundations.ThresholdGSProgrammedExecution
