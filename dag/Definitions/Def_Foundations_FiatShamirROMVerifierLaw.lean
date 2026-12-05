import Definitions.Def_Foundations_FiatShamirROMSound

/-! # Relating the transcript bound to the stable ROMNIProof experiment
This local law specifies the decision bit of the verifier on every statement and proof
from any shared table. A malformed proof or overlength coordinate is rejected. The public
hash used in the marginal only changes the hidden log tag on the final query. -/
namespace Foundations.FiatShamirROMVerifierLaw
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMSound
open scoped ENNReal

def accepts (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (y t z c : Word) : Prop :=
  (encodeTuple [y,t]).length ≤ h.maxInput ∧ IsChal p c ∧
  ∃ a : R.Y, y=R.encY a ∧ Accepting p I a t c z

open Classical in
noncomputable def decision (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (y π : Word) (s : ROM.State) : PMF Word :=
  match decodeArgs 2 π with
  | some [t,z] => (ROM.hash h true (encodeTuple [y,t]) s).map fun r => [decide (accepts h R p I y t z r.1)]
  | _ => PMF.pure [false]

def Law (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation) := ∀ y π s,
  (ROMNIProof.verify h R params J y π s).map Prod.fst = decision h R p I y π s

private theorem accepts_false (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y t z c : Word) :
    (accepts h R p I y t z c ∧ ∃ a : R.Y, y=R.encY a ∧ ¬ R.InL a) ↔
      forgery h R p I (some (y,t,z,c)) := by
  constructor
  · rintro ⟨⟨len,hc,a,ha,acc⟩,a',ha',bad⟩
    have eq := R.encY.injective (ha.symm.trans ha')
    exact ⟨len,a,ha,eq ▸ bad,hc,acc⟩
  · rintro ⟨len,a,ha,bad,hc,acc⟩
    exact ⟨⟨len,hc,a,ha,acc⟩,a,ha,bad⟩

theorem experiment (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation) (law : Law h R p I params J) (A : Machine 1) :
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} =
    (execution h A (NIProof.paramsWord R params)).toOuterMeasure {r | forgery h R p I r.1} := by
  classical
  unfold ROMNIProof.experiment execution client
  rw [ProbOracleComp.runWith_bind,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  congr 1
  funext r
  congr 1
  unfold candidate
  cases e : decodeArgs 2 r.1 with
  | none => simp [e,ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,forgery]
  | some fields =>
    rcases fields with _ | ⟨y,_ | ⟨π,_ | ⟨a,l⟩⟩⟩ <;>
      simp [ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,forgery] <;> try done
    let E : Set Word := {v | v=[true] ∧ ∃ a : R.Y, y=R.encY a ∧ ¬R.InL a}
    change (ROMNIProof.verify h R params J y π r.2).toOuterMeasure (Prod.fst ⁻¹' E) = _
    rw [← PMF.toOuterMeasure_map_apply,law]
    unfold decision
    cases e' : decodeArgs 2 π with
    | none => simp [ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,forgery,E]
    | some pair =>
      rcases pair with _ | ⟨t,_ | ⟨z,_ | ⟨a,l⟩⟩⟩ <;>
        simp [ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,forgery,E] <;> try done
      congr 1
      ext v
      simpa [forgery,E] using accepts_false h R p I y t z v.1

end Foundations.FiatShamirROMVerifierLaw
