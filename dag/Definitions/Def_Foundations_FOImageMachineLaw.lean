import Definitions.Def_Foundations_FOFalsePositive
/-! # FO false-positive bound for the two-port machine
Port zero tests an image. Port one reads coins at a valid message. The
reply at an out-of-domain public query is empty. The challenge coins
are initially installed, so an adaptive test decrypting to the secret
message can only match its unique challenge ciphertext. -/
namespace Foundations.FOImageMachineLaw
open SigabaNeo Cslib Cslib.Probability ROM FOFalsePositive
open scoped ENNReal
variable {M R : Type} [Fintype M] [DecidableEq M] [Finite R]
variable (coins : PMF R) (E : M → R → Word) (D : Word → Option M)
variable (challenge : Word) (parse : Word → Option M) (encode : R → Word)

def addr (q : Fin 2 × Word) : Option (M ⊕ Word) :=
  if q.1=0 then some (.inr q.2) else (parse q.2).map Sum.inl

def wire : (i : M ⊕ Word) → Resp R i → Word
  | .inl _, r => encode r
  | .inr _, b => [b]

noncomputable def sim (q : Fin 2 × Word) (k : Cache M R) :=
  match addr parse q with
  | none => PMF.pure ([],k)
  | some i => (lazy coins E D challenge i k).map (Prod.map (wire encode i) id)

noncomputable def real (T : M → R) (q : Fin 2 × Word) :=
  match addr parse q with
  | none => PMF.pure []
  | some i => (eager E D challenge T i).map (wire encode i)

def price (q : Fin 2 × Word) : ℕ := if q.1=0 then 1 else 0

private theorem same {α σ τ : Type} (v : PMF α) (k : σ) (rel : σ → PMF τ) :
    ((v.map (·,k)).bind fun x => (rel x.2).map (x.1,·)) =
    ((rel k).bind fun T => v.map (·,T)) := by
  simp only [PMF.map,PMF.bind_bind,Function.comp_def,PMF.pure_bind]
  exact PMF.bind_comm _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem program {α : Type} (ε : ℝ≥0∞) (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (P : ProbOracleComp (fun _ : Fin 2 × Word => Word) α) (Q : ℕ)
    (bound : P.IsCostBounded (Sum.elim (fun _ => 0) price) Q)
    (k : Cache M R) :
    CloseTo ((ProbOracleComp.runWith (sim coins E D challenge parse encode) P k).map Prod.fst)
      ((RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (real E D challenge parse encode T)) P) (Q*ε) := by
  apply OracleComp.closeTo_run_interpret_simulation_readOnly (Sum.elim (fun _ => 0) price)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (sim coins E D challenge parse encode))
    (fun T => OracleComp.sumHandler ProbComp.unifOracle (real E D challenge parse encode T))
    _ ε _ _ bound k
  intro q s
  cases q with
  | inl n =>
    simp only [OracleComp.sumHandler_inl,Sum.elim_inl,Nat.cast_zero,zero_mul]
    have eq := same (ProbComp.unifOracle n) s (RandomOracle.complete (fun _ : M => coins))
    exact eq ▸ CloseTo.refl _
  | inr q =>
    simp only [OracleComp.sumHandler_inr,Sum.elim_inr]
    cases ha : addr parse q with
    | none =>
      simp [sim,real,ha,PMF.map]
      exact (CloseTo.refl _).mono zero_le
    | some i =>
      have h := (step coins E D challenge ε spread i s).map
        (Prod.map (wire encode i) (id : (M → R) → (M → R)))
      have c : cost i=price q := by
        by_cases op : q.1=0
        · simp [addr,op] at ha;subst i;simp [cost,price,op]
        · cases hp : parse q.2 with
          | none => simp [addr,op,hp] at ha
          | some m => simp [addr,op,hp] at ha;subst i;simp [cost,price,op]
      rw [c] at h
      simpa only [sim,real,OracleComp.sumHandler,ha,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map,id_eq] using h
theorem machine (ε : ℝ≥0∞) (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (A : Machine 2) (input : Word) (Q : ℕ)
    (bound : (A.machine.runOracle A.time input).IsCostBounded (Sum.elim (fun _ => 0) price) Q)
    (k : Cache M R) :
    CloseTo ((A.runWith (sim coins E D challenge parse encode) input k).map Prod.fst)
      ((RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (real E D challenge parse encode T)) (A.machine.runOracle A.time input)) (Q*ε) :=
  program coins E D challenge parse encode ε spread _ Q bound k

end Foundations.FOImageMachineLaw
