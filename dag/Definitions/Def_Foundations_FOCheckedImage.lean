import Definitions.Def_Foundations_FOImageMachineLaw
/-! # Private re-encryption versus public-cache-only image tests
Expanding each genuine image query into a private coins-oracle lookup
gives the same marginal law as an eager oracle. Combined with the
adaptive cache-completion bound, this compares the two lazy games
directly from any initially programmed challenge entry. -/
namespace Foundations.FOCheckedImage
open Cslib Cslib.Probability FOFalsePositive
open scoped ENNReal
variable {M R C α : Type} [Fintype M] [DecidableEq M] [Finite R] [DecidableEq C]
variable (coins : PMF R) (E : M → R → C) (D : C → Option M) (ch : C)

def expand : (q : M ⊕ C) → OracleComp (fun _ : M => R) (Resp R q)
  | .inl m => OracleComp.query m
  | .inr c => if c=ch then pure true else
    match D c with
    | none => pure false
    | some m => (fun r => decide (E m r=c)) <$> OracleComp.query m

theorem point (T : M → R) (q : M ⊕ C) :
    OracleComp.interpret (fun m => PMF.pure (T m)) (expand E D ch q)=eager E D ch T q := by
  cases q with
  | inl m => simp [expand,eager]
  | inr c =>
    by_cases he : c=ch
    · simp [he,expand,eager,check]
    · cases hd : D c <;> simp [he,hd,expand,eager,check]

noncomputable def checked (P : OracleComp (Resp (M:=M) (C:=C) R) α) (k : Cache M R) :=
  ((OracleComp.interpret (RandomOracle.answer (fun _ => coins))
    (OracleComp.interpret (expand E D ch) P)).run k).map Prod.fst

theorem complete_eq (P : OracleComp (Resp (M:=M) (C:=C) R) α) (k : Cache M R) :
    checked coins E D ch P k=(RandomOracle.complete (fun _ : M => coins) k).bind fun T =>
      OracleComp.interpret (eager E D ch T) P := by
  let prog := OracleComp.interpret (expand E D ch) P
  have eq := congrArg (PMF.map Prod.fst)
    (RandomOracle.run_interpret_answer_complete (fun _ : M => coins) prog k)
  simp only [PMF.monad_bind_eq_bind,PMF.map_bind,PMF.map_comp,Function.comp_def] at eq
  simp only [show ∀ a : α,(fun _ : M → R => a)=Function.const _ a from fun _ => rfl,
    PMF.map_const,PMF.map_id] at eq
  unfold checked
  calc _ = _ := eq
       _ = _ := by
         congr 1 with T : 1
         change (OracleComp.interpret (fun m => PMF.pure (T m)) prog).map id=_
         rw [PMF.map_id,show prog=OracleComp.interpret (expand E D ch) P from rfl,OracleComp.interpret_interpret]
         simp_rw [point]

theorem false_positive (ε : ℝ≥0∞) (spread : ∀ m c,coins.toOuterMeasure {r | E m r=c}≤ε)
    (P : OracleComp (Resp (M:=M) (C:=C) R) α) (Q : ℕ) (bound : P.IsCostBounded cost Q)
    (k : Cache M R) :
    CloseTo (checked coins E D ch P k)
      (((OracleComp.interpret (lazy coins E D ch) P).run k).map Prod.fst) (Q*ε) := by
  rw [complete_eq]
  exact (adaptive coins E D ch ε spread P Q bound k).symm

end Foundations.FOCheckedImage
