import Definitions.Def_Foundations_BonehBoyenStrongTranscript
import CslibFrontier.Probability.Product

/-! # Fresh-nonce collisions after an adaptive SG signing transcript
After the machine selects its forgery, an unseen input of the uniform
function remains independent of the transcript, including the private
master read. This gives an exact 1/q factor per fresh terminal output.
-/
namespace Foundations.BonehBoyen.FreshForgery
open SigabaNeo Cslib
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def traced {α : Type} (k : ℕ) (P : ProbOracleComp (AdaptivePolynomial.Reply F) α)
    (f : F → F) := ProbOracleComp.runWith (AdaptivePolynomial.lookup k f) P []
noncomputable def reveal {α : Type} (k : ℕ) (P : ProbOracleComp (AdaptivePolynomial.Reply F) α)
    (pick : α → F) :=
  (Probability.PMF.uniformOfFintype (F → F)).bind fun f =>
    (traced k P f).map fun z => (z,f (pick z.1))

theorem unseen {α : Type} (k : ℕ) (P : ProbOracleComp (AdaptivePolynomial.Reply F) α)
    (pick : α → F) (z : α × List F) (r : F) (fresh : pick z.1∉z.2) :
    reveal k P pick (z,r) =
      (Fintype.card F : ℝ≥0∞)⁻¹ * ((Probability.PMF.uniformOfFintype (F → F)).bind (traced k P)) z := by
  classical
  let x := pick z.1
  have localEq (f : F → F) (y : F) :
      traced k P (Function.update f x y) z=traced k P f z := by
    apply AdaptivePolynomial.locality
    intro i hi
    have ne : i≠x := fun h => fresh (by simpa only [h] using hi)
    exact Function.update_of_ne ne y f
  have coord (f : F → F) (y : F) :
      ((traced k P (Function.update f x y)).map (fun s => (s,Function.update f x y (pick s.1)))) (z,r) =
      if r=y then traced k P f z else 0 := by
    rw [PMF.map_apply]
    have eq (t : α × List F) : ((z,r)=(t,Function.update f x y (pick t.1))) ↔ t=z ∧ r=y := by
      constructor
      · rintro h
        obtain ⟨rfl,h⟩ := Prod.mk.inj h
        exact ⟨rfl,by simpa [x] using h⟩
      · rintro ⟨rfl,rfl⟩;simp [x]
    simp_rw [eq]
    by_cases h : r=y <;> simp [h,localEq]
  rw [reveal,Probability.PMF.bind_uniformOfFintype_update x,PMF.bind_apply]
  simp only [PMF.bind_apply,coord]
  have collapse (y : F) :
      (∑' f, (Probability.PMF.uniformOfFintype (F → F)) f * (if r=y then traced k P f z else 0)) =
      if r=y then ∑' f, (Probability.PMF.uniformOfFintype (F → F)) f * traced k P f z else 0 := by
    split <;> simp_all
  simp only [collapse,Probability.PMF.uniformOfFintype_apply,mul_ite,mul_zero]
  simp

/-- The actual signing interaction up to the moment of producing the
candidate; every honest query at the master returns the saved value. -/
noncomputable def before (p : Signature.Params) (Q : ℕ) (a : F) (read : Word → F)
    (encode : F × F → Word) (pk : F → Word) (A : Machine 1) :
    ProbOracleComp (AdaptivePolynomial.Reply F) (Word × AdaptiveForgery.Journal) := do
  let β ← ProbOracleComp.query a
  (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (StrongTranscript.signing p Q a β read encode))
    (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord p,pk β]))).run []

theorem nonce (p : Signature.Params) (Q : ℕ) (a : F) (read : Word → F)
    (encode : F × F → Word) (pk : F → Word) (A : Machine 1)
    (msg nonceOf : Word → F) (z : (Word × AdaptiveForgery.Journal) × List F)
    (fresh : msg z.1.1∉z.2) :
    let P := before p Q a read encode pk A
    reveal (Q+2) P (fun r => msg r.1) (z,nonceOf z.1.1) =
      (Fintype.card F : ℝ≥0∞)⁻¹ *
        ((Probability.PMF.uniformOfFintype (F → F)).bind (traced (Q+2) P)) z :=
  unseen _ _ _ _ _ fresh

end Foundations.BonehBoyen.FreshForgery
