import Definitions.Def_Foundations_Impl_SchnorrID_Split
import Definitions.Def_Foundations_FSReplayFailure

/-! # Simultaneous saved prefixes of a native probabilistic oracle run
Record the live continuation and incoming state at every external call of the one
original run. For any slot, the joint law of the prefix, reply and eventual outcome
is identical to pausing before that slot, sampling its reply, and running the saved
continuation with fresh private randomness. This keeps correlations between slots. -/
namespace Foundations.FSSavedRun
open Cslib SigabaNeo ROM
variable {Q σ α : Type}
abbrev Head (Q σ α : Type) := Q × σ × (Word → Split.Prog Q Word α)
abbrev Frame (Q σ α : Type) := Head Q σ α × Word
abbrev History (Q σ α : Type) := (α × σ) × List (Frame Q σ α)
abbrev Cut (Q σ α : Type) := (α × σ) ⊕ Head Q σ α

variable (O : Q → StateT σ PMF Word)

noncomputable def walk : Split.Prog Q Word α → σ → PMF (History Q σ α)
  | .pure x,s => PMF.pure ((x,s),[])
  | .liftBind (.inl n) k,s => (ProbComp.unifOracle n).bind fun a => walk (k a) s
  | .liftBind (.inr q) k,s => (O q s).bind fun r =>
    (walk (k r.1) r.2).map fun h => (h.1,((q,s,k),r.1)::h.2)

theorem erase (P : Split.Prog Q Word α) (s : σ) :
    (walk O P s).map Prod.fst = ProbOracleComp.runWith O P s := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure x => simp [walk]
  | liftBind q k ih =>
    cases q with
    | inl n => rw [walk,Split.runWith_liftBind_inl,PMF.map_bind]; simp only [ih]
    | inr q =>
      rw [walk,Split.runWith_liftBind_inr,PMF.map_bind]
      simp only [PMF.map_comp,Function.comp_def,ih]

noncomputable def pause : Split.Prog Q Word α → σ → ℕ → PMF (Cut Q σ α)
  | .pure x,s,_ => PMF.pure (.inl (x,s))
  | .liftBind (.inl n) k,s,j => (ProbComp.unifOracle n).bind fun a => pause (k a) s j
  | .liftBind (.inr q) k,s,0 => PMF.pure (.inr (q,s,k))
  | .liftBind (.inr q) k,s,j+1 => (O q s).bind fun r => pause (k r.1) r.2 j

def observe (j : ℕ) (h : History Q σ α) : Cut Q σ α × Option Word × (α × σ) :=
  match h.2[j]? with
  | none => (.inl h.1,none,h.1)
  | some f => (.inr f.1,some f.2,h.1)

noncomputable def after : Cut Q σ α → PMF (Cut Q σ α × Option Word × (α × σ))
  | .inl v => PMF.pure (.inl v,none,v)
  | .inr (q,s,k) => (O q s).bind fun r => (ProbOracleComp.runWith O (k r.1) r.2).map fun v =>
    (.inr (q,s,k),some r.1,v)

/-- All positions are read from the same original history. The remainder retains
the external handler state at the slot and runs the machine's saved continuation. -/
theorem factor (P : Split.Prog Q Word α) (s : σ) (j : ℕ) :
    (walk O P s).map (observe j) = (pause O P s j).bind (after O) := by
  induction P using PFunctor.FreeM.recOn generalizing s j with
  | pure x => simp [walk,pause,observe,after]
  | liftBind q k ih =>
    cases q with
    | inl n => simp [walk,pause,PMF.map_bind,PMF.bind_bind,ih]
    | inr q =>
      cases j with
      | zero =>
        simp only [walk,pause,PMF.map_bind,PMF.map_comp,PMF.pure_bind,after]
        apply congrArg
        funext r
        rw [← erase O (k r.1) r.2,PMF.map_comp]
        rfl
      | succ j =>
        simp only [walk,pause,PMF.map_bind,PMF.map_comp,PMF.bind_bind]
        apply congrArg
        funext r
        exact ih r.1 r.2 j

end Foundations.FSSavedRun
