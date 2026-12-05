import Definitions.Def_Foundations_FOQueryEvent
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
/-! # FO private image tests and the challenge on the same random oracle
The challenger draws the challenge coins by privately querying the secret
coordinate before the adversary sees its input. Every true image test
uses that same oracle for re-encryption. The alternative challenger keeps
only the initially planted coins and coins exposed by public queries. -/
namespace Foundations.FORealChallenge
open Cslib Probability ROM FOFalsePositive FOImageMachineLaw
open scoped ENNReal
variable {M α : Type} [Fintype M] [DecidableEq M]
variable (p : ROM.Params) (code : M ↪ Word) (fits : ∀ x,(code x).length≤p.maxInput)
abbrev Bits (p : ROM.Params) := Fin p.outLen → Bool
abbrev Program (M α : Type) := ProbOracleComp (fun _ : M => Word) α
abbrev Client (α : Type) := ProbOracleComp (fun _ : Fin 2 × Word => Word) α
variable (E : M → Word → Word) (D : Word → Option M) (parse : Word → Option M)
def query (challenge : Word) (q : Fin 2 × Word) : Program M Word :=
  if q.1=0 then
    if q.2=challenge then pure [true] else
    match D q.2 with
    | none => pure [false]
    | some m => (fun r => [decide (E m r=q.2)]) <$> ProbOracleComp.query m
  else match parse q.2 with
    | none => pure []
    | some m => ProbOracleComp.query m

def encryption (m : M) (b : Bits p) := E m (List.ofFn b)
def challengeProgram (x : M) (P : Word → Client α) : Program M α := do
  let r ← ProbOracleComp.query x
  let c := E x r
  ProbOracleComp.simulate (query E D parse c) (P c)

noncomputable def realGame (x : M) (P : Word → Client α) :=
  (ProbOracleComp.runWith (fun m => ROM.hash p false (code m))
    (challengeProgram E D parse x P) empty).map Prod.fst

noncomputable def simGame (x : M) (P : Word → Client α) :=
  (PMF.uniformOfFintype (Bits p)).bind fun r =>
    let c := encryption p E x r
    (ProbOracleComp.runWith
      (sim (PMF.uniformOfFintype (Bits p)) (encryption p E) D c parse List.ofFn)
      (P c) (Function.update (fun _ => none) x (some r))).map Prod.fst

set_option backward.isDefEq.respectTransparency false in
private theorem eval_query (T : M → Bits p) (c : Word) (q : Fin 2 × Word) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun m => PMF.pure (List.ofFn (T m))))
      (query E D parse c q)=real (encryption p E) D c parse List.ofFn T q := by
  by_cases op : q.1=0
  · by_cases hc : q.2=c
    · simp [query,op,hc,real,addr,eager,check,wire,PMF.pure_map] <;> exact (PMF.pure_map _ _).symm
    · cases hd : D q.2 <;> simp [query,op,hc,hd,real,addr,eager,check,wire,ProbOracleComp.query,encryption,PMF.pure_map,OracleComp.sumHandler] <;> exact (PMF.pure_map _ _).symm
  · cases hd : parse q.2 <;> simp [query,op,hd,real,addr,eager,wire,ProbOracleComp.query,PMF.pure_map,OracleComp.sumHandler] <;> exact (PMF.pure_map _ _).symm

include fits in
theorem false_positive (x : M) (P : Word → Client α) (ε : ℝ≥0∞)
    (spread : ∀ m c,(PMF.uniformOfFintype (Bits p)).toOuterMeasure {r | encryption p E m r=c}≤ε)
    (Q : ℕ) (bud : ∀ c,(P c).IsCostBounded (Sum.elim (fun _ => 0) price) Q) :
    CloseTo (realGame p code E D parse x P) (simGame p E D parse x P) (Q*ε) := by
  classical
  let dist := PMF.uniformOfFintype (Bits p)
  let run := fun (c : Word) (T : M → Bits p) => OracleComp.interpret (OracleComp.sumHandler
    ProbComp.unifOracle (real (encryption p E) D c parse List.ofFn T)) (P c)
  have first : realGame p code E D parse x P =
      (RandomOracle.complete (fun _ : M => dist) (fun _ => none)).bind fun T =>
        run (encryption p E x (T x)) T := by
    rw [realGame,ROM.lazy_eq_eager p code fits]
    apply congrArg (PMF.bind _)
    funext T
    simp only [challengeProgram,OracleComp.interpret_bind,ProbOracleComp.query,
      OracleComp.interpret_query,OracleComp.sumHandler_inr,PMF.monad_bind_eq_bind,PMF.pure_bind,
      ProbOracleComp.interpret_simulate]
    simp_rw [eval_query]
    rfl
  have split := RandomOracle.answer_complete (fun _ : M => dist) (fun _ => none) x
  simp only [PMF.monad_bind_eq_bind,RandomOracle.answer_of_none (fun _ : M => dist) (fun _ => none) x rfl,PMF.bind_map,Function.comp_def] at split
  have eq := congrArg (fun g : PMF (Bits p × (M → Bits p)) =>
    g.bind fun z => run (encryption p E x z.1) z.2) split
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def] at eq
  rw [first,←eq]
  unfold simGame
  apply CloseTo.bind_right
  intro r _
  exact (program dist (encryption p E) D _ parse List.ofFn ε spread _ Q (bud _) _).symm
end Foundations.FORealChallenge
