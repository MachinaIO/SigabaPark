import Definitions.Def_Foundations_SigmaReplayClosedSplice

/-! Observable discrepancy at two one-bit verifier queries, conditioned on the
old second challenge being true. The observer reports the second challenge. -/
namespace Foundations.SigmaBookReplayTwoQuery
open SigabaNeo Cslib
def second (v : Fin 2 → Bool) := v 1
def old : Fin 2 → Bool := fun _ => true
noncomputable def frozen :=
  (Probability.PMF.uniformOfFintype Bool).map fun b => second (Function.update old 0 b)
noncomputable def book :=
  (Probability.PMF.uniformOfFintype Bool).bind fun a =>
    (Probability.PMF.uniformOfFintype Bool).map fun b => second (Fin.cons a (fun _ => b))
theorem distinguishes : (frozen true).toReal=1 ∧ (book true).toReal=1/2 := by
  have project : (fun b : Bool => second (Function.update old 0 b))=Function.const Bool true := by
    funext b;rfl
  rw [frozen,project,PMF.map_const]
  simp [book,second,PMF.pure_apply,Probability.PMF.uniformOfFintype_apply]
end Foundations.SigmaBookReplayTwoQuery
