import Definitions.Def_Foundations_OAEPTagValidation
import Definitions.Def_Foundations_OAEPEagerPublicGame
/-! # Adaptive checksum queries with random challenge coins and replay state
Each high-level query samples a public computation, which either answers
directly, reads one checksum, or tests one claimed checksum. Its final
answer and journal can both depend on the result. The missing checksum
coordinates are resampled by cache completion, including after repeat tests. -/
namespace Foundations.OAEPCheckCommands
open SigabaNeo Cslib Cslib.Probability ROM FOFalsePositive
open scoped ENNReal
variable {X R C S : Type} [Fintype X] [DecidableEq X] [Finite R] [DecidableEq C]

abbrev Action (X R C S : Type) := (Word × S) ⊕ (Σ q : X ⊕ C,Resp R q → Word × S)
def attach {A B D : Type} (f : A → Word × B) (r : A × D) := ((f r.1).1,(f r.1).2,r.2)

noncomputable def eval {D : Type} (h : (q : X ⊕ C) → StateT D PMF (Resp R q))
    (d : D) : Action X R C S → PMF (Word × S × D)
  | .inl z => PMF.pure (z.1,z.2,d)
  | .inr ⟨q,f⟩ => (h q d).map (attach f)

noncomputable def eagerH (E : X → R → C) (D : C → Option X) (ch : C)
    (q : X ⊕ C) (t : X → R) := (eager E D ch t q).map (·,t)

noncomputable def complete (coins : PMF R) (s : S × Cache X R) :=
  (RandomOracle.complete (fun _ : X => coins) s.2).map (s.1,·)

private theorem atomic (coins : PMF R) (E : X → R → C) (D : C → Option X) (ch : C)
    (ε : ℝ≥0∞) (spread : ∀ x c,coins.toOuterMeasure {r | E x r=c}≤ε) (k : Cache X R)
    (a : Action X R C S) :
    CloseTo ((eval (lazy coins E D ch) k a).bind fun z => (complete coins z.2).map (z.1,·))
      ((RandomOracle.complete (fun _ : X => coins) k).bind fun t => eval (eagerH E D ch) t a) ε := by
  cases a with
  | inl z =>
    simp only [eval,PMF.pure_bind,complete,PMF.map_comp,PMF.bind_pure_comp,Function.comp_def]
    exact (CloseTo.refl _).mono zero_le
  | inr p =>
    obtain ⟨q,f⟩ := p
    have h := (step coins E D ch ε spread q k).map (attach f)
    simp only [eval,complete,eagerH,PMF.bind_map,PMF.map_comp,PMF.map_bind,Function.comp_def,attach] at h ⊢
    apply h.mono
    cases q <;> simp [cost]

noncomputable def handler {I U : Type} (choose : I → S → PMF (Action X R C S))
    (h : (q : X ⊕ C) → StateT U PMF (Resp R q)) (i : I) (s : S × U) :=
  (choose i s.1).bind (eval h s.2)

theorem query_step {I : Type} (coins : PMF R) (E : X → R → C) (D : C → Option X) (ch : C)
    (ε : ℝ≥0∞) (spread : ∀ x c,coins.toOuterMeasure {r | E x r=c}≤ε)
    (choose : I → S → PMF (Action X R C S)) (i : I) (s : S × Cache X R) :
    CloseTo ((handler choose (lazy coins E D ch) i s).bind fun z => (complete coins z.2).map (z.1,·))
      ((complete coins s).bind (handler choose (eagerH E D ch) i)) ε := by
  simp only [handler,complete,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm (RandomOracle.complete (fun _ : X => coins) s.2) (choose i s.1)]
  exact CloseTo.bind_right _ (fun a _ => atomic coins E D ch ε spread s.2 a)

theorem adaptive {ops : ℕ} (coins : PMF R) (E : X → R → C) (D : C → Option X) (ch : C)
    (ε : ℝ≥0∞) (spread : ∀ x c,coins.toOuterMeasure {r | E x r=c}≤ε)
    (choose : Fin ops × Word → S → PMF (Action X R C S)) (A : Machine ops) (arg : Word)
    (s : S × Cache X R) :
    CloseTo (((A.runWith (handler choose (lazy coins E D ch)) arg s).bind fun z =>
      (complete coins z.2).map (z.1,·)))
      ((complete coins s).bind fun t => A.runWith (handler choose (eagerH E D ch)) arg t)
      (A.time*ε) := by
  apply OracleComp.closeTo_run_interpret_simulation _ _ _ _ ε _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
  rintro (u|q) st
  · change CloseTo (((StateT.lift (ProbComp.unifOracle u) st).bind fun z => (complete coins z.2).map (z.1,·)))
      ((complete coins st).bind fun t => StateT.lift (ProbComp.unifOracle u) t) _
    simp only [StateT.lift,bind,pure,PMF.bind_bind,PMF.pure_bind]
    rw [PMF.bind_comm (complete coins st) (ProbComp.unifOracle u)]
    exact (CloseTo.refl _).mono zero_le
  · simpa using query_step coins E D ch ε spread choose q st
end Foundations.OAEPCheckCommands
