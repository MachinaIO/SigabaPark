import Definitions.Def_Foundations_ThresholdDKGSealedExecution
import Definitions.Def_Foundations_ThresholdGSBlameGame

/-! Adaptive execution of the sealed dealer board with proof verification. The
environment can base its next action on prior public releases and private state.
Replacing verification by a sound relation check charges only fresh eligible
false submissions. The complete final board and environment state are compared. -/
namespace Foundations.ThresholdDKGAdaptiveExecution
open Cslib Probability ThresholdDKGSealedExecution
open scoped ENNReal
variable {N : ℕ} {A S : Type}
abbrev State (N : ℕ) (A S : Type) := Board N A × S
abbrev Driver (N : ℕ) (A S : Type) := Option (Board N A) → S → PMF ((Fin N × A) × S)

noncomputable def step (t : ℕ) (env : Driver N A S) (check : Fin N → A → Bool) (s : State N A S) :=
  (env (publicView t s.1) s.2).map fun z => (deliver t check s.1 z.1,z.2)
noncomputable def execute (t : ℕ) (env : Driver N A S) (check : Fin N → A → Bool) :
    ℕ → State N A S → PMF (State N A S)
  | 0,s => PMF.pure s
  | r+1,s => (step t env check s).bind (execute t env check r)

open Classical in
noncomputable def sound (check : Fin N → A → Bool) (relation : Fin N → A → Prop) (i : Fin N) (a : A) :=
  check i a && decide (relation i a)

def falseSubmission (t : ℕ) (check : Fin N → A → Bool) (rel : Fin N → A → Prop)
    (s : Board N A) (m : Fin N × A) :=
  (ids s).card<t ∧ (s m.1).isNone ∧ check m.1 m.2=true ∧ ¬rel m.1 m.2

theorem execution (t : ℕ) (env : Driver N A S) (check : Fin N → A → Bool) (rel : Fin N → A → Prop)
    (ε : ℝ≥0∞) (soundness : ∀ s : State N A S, (env (publicView t s.1) s.2).toOuterMeasure
      {z | falseSubmission t check rel s.1 z.1}≤ε) (r : ℕ) (s : State N A S) :
    CloseTo (execute t env check r s) (execute t env (sound check rel) r s) (r*ε) := by
  classical
  have one (s : State N A S) : CloseTo (step t env check s) (step t env (sound check rel) s) ε := by
    apply (ThresholdGSBlameGame.map_error _ _ _ {z | falseSubmission t check rel s.1 z.1} ?_).mono (soundness s)
    rintro ⟨⟨i,a⟩,s'⟩ hn
    by_cases h : (ids s.1).card<t ∧ (s.1 i).isNone ∧ check i a=true
    · have hr : rel i a := by by_contra hbad;exact hn ⟨h.1,h.2.1,h.2.2,hbad⟩
      simp [deliver,sound,h.1,h.2.1,h.2.2,hr]
    · have h' : ¬((ids s.1).card<t ∧ (s.1 i).isNone ∧ sound check rel i a=true) := by
        intro ok
        have both := Bool.and_eq_true_iff.mp ok.2.2
        exact h ⟨ok.1,ok.2.1,both.1⟩
      simp only [deliver,h,h',ite_false]
  induction r generalizing s with
  | zero => intro E;simp [execute]
  | succ r ih =>
    have hh := (one s).bind (f:=execute t env check r) (g:=execute t env (sound check rel) r) (fun z _ => ih z)
    simpa only [execute,Nat.cast_succ,add_mul,one_mul,add_comm] using hh

end Foundations.ThresholdDKGAdaptiveExecution
