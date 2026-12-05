import Definitions.Def_Foundations_DHSigncryptionROM
import Definitions.Def_Foundations_ThresholdForwardCall

/-! # Adaptive extraction using the interactive DH decision channel
The scan submits a framed pair for each inspected coordinate and stops at
the first accepting answer. Its public program only receives the base and
the query log. The exponent is private to the decision challenger. -/
namespace Foundations.DHDecisionScan
open SigabaNeo Cslib ROM DHSigncryptionROM DLog

def scan {n : ℕ} (op : Fin n) (u : Word) : List Word →
    ProbOracleComp (fun _ : Fin n × Word => Word) (Option Word)
  | [] => pure none
  | z::zs => do
    let answer ← ProbOracleComp.query (op,encodeTuple [u,z])
    if answer=[true] then pure (some z) else scan op u zs

noncomputable def host {n : ℕ} (G : GroupDesc) (exps : Fin n → ℕ) (q : Fin n × Word)
    (k : ℕ) : PMF (Word × ℕ) := PMF.pure (test G (exps q.1) q.2,k+1)

noncomputable def fields (arity slot : ℕ) (log : List Word) := log.map fun q => (decodeTuple arity q).getD slot []

noncomputable def visits (accept : Word → Bool) : List Word → ℕ
  | [] => 0
  | z::zs => if accept z then 1 else visits accept zs + 1

theorem visits_le (accept : Word → Bool) (zs : List Word) : visits accept zs ≤ zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases h : accept z <;> simp [visits,h] <;> omega

theorem law {n : ℕ} (G : GroupDesc) (exps : Fin n → ℕ) (op : Fin n) (u : Word) (zs : List Word)
    (k : ℕ) :
    let ok := fun z => test G (exps op) (encodeTuple [u,z]) == [true]
    ProbOracleComp.runWith (host G exps) (scan op u zs) k =
      PMF.pure (zs.find? ok,k+visits ok zs) := by
  induction zs generalizing k with
  | nil => simp [scan,visits]
  | cons z zs ih =>
    by_cases yes : test G (exps op) (encodeTuple [u,z])=[true]
    · simp [scan,host,yes,List.find?,visits]
    · simp [scan,host,yes,List.find?,visits,ih,beq_eq_false_iff_ne.mpr yes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Foundations.DHDecisionScan
