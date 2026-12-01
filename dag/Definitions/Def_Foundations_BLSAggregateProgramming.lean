import Definitions.Def_Foundations_BLSAggregateExtraction
import Definitions.Def_Foundations_BLSSimulation
import Definitions.Def_Foundations_BLSKeyEncoding

/-! # Adaptive aggregate transcripts under programmed message and possession hashes -/
namespace Foundations.BLSAggregateProgramming
open SigabaNeo Cslib Pairing ROM BLSGroupROM BLSAggregateROM
variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

def messageMarks (pop : Bool) (a : Scalar P) (marks : I → Bool) (x : Option (Key P) × I) :=
  (pop || decide (x.1 = some (key P a))) && marks x.2

def possessionMarks (a : Scalar P) (k : Key P) := decide (k ≠ key P a)

theorem message_rule (pop : Bool) (a : Scalar P) (marks : I → Bool) (k : Key P) (m : I) :
    messageMarks P pop a marks ((if pop then none else some k),m) =
      ((pop || decide (k = key P a)) && marks m) := by
  cases pop <;> simp [messageMarks]

/-- Both independent table translations preserve the joint law for any observer,
including adaptive machines which also use the translated possession key. -/
theorem observer {T : Type} (pop : Bool) (a b : Scalar P) (marks : I → Bool)
    (useTables : Hash (I:=I) P → PopHash P → PMF T) :
    ((Probability.PMF.pi (fun _ : Option (Key P) × I => uniformScalar P)).bind fun H =>
       (Probability.PMF.pi (fun _ : Key P => uniformScalar P)).bind fun J =>
        useTables (BLSSimulation.shifted P b (messageMarks P pop a marks) H)
          (BLSSimulation.shifted P b (possessionMarks P a) J)) =
    ((Probability.PMF.pi (fun _ : Option (Key P) × I => uniformScalar P)).bind fun H =>
       (Probability.PMF.pi (fun _ : Key P => uniformScalar P)).bind (useTables H)) := by
  have h := congrArg₂ (fun (D : PMF (Hash (I:=I) P)) (E : PMF (PopHash P)) =>
      D.bind fun H => E.bind (useTables H))
    (BLSSimulation.table_shift P b (messageMarks P pop a marks))
    (BLSSimulation.table_shift P b (possessionMarks P a))
  simpa only [PMF.bind_map,Function.comp_def] using h

noncomputable def transcript (pop : Bool) (Q N : ℕ) (A : Machine (if pop then 3 else 2))
    (a : Scalar P) (H : Hash (I:=I) P) (J : PopHash P) := do
  let pk := publicKey P pop J a
  let (w,signed) ← A.runWith (handler P code pop Q H J a) pk []
  return finish P code pop N H J pk w signed

theorem adaptive (pop : Bool) (Q N : ℕ) (A : Machine (if pop then 3 else 2))
    (b : Scalar P) (marks : I → Bool) :
    ((uniformScalar P).bind fun a =>
      (Probability.PMF.pi (fun _ : Option (Key P) × I => uniformScalar P)).bind fun H =>
      (Probability.PMF.pi (fun _ : Key P => uniformScalar P)).bind fun J =>
        transcript P code pop Q N A a (BLSSimulation.shifted P b (messageMarks P pop a marks) H)
          (BLSSimulation.shifted P b (possessionMarks P a) J)) =
      experiment P code pop Q N A := by
  simp_rw [observer P pop _ b marks (transcript P code pop Q N A _)]
  rfl

end Foundations.BLSAggregateProgramming
