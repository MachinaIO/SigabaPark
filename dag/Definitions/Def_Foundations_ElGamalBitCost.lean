import Definitions.Def_Foundations_ElGamalBitChecks

/-! # Uniform cost for all five algorithms of the disjunctive bit proof -/
namespace Foundations.ElGamalBitChecks
open SigabaNeo MerkleBounds ElGamalBitMachines
structure Charges where
  precision : ℕ
  sampleCap : ℕ
  verifyCap : ℕ
  commit : Machine
  sim : Machine
  response : Machine
  project : Machine
  verify : Machine
  pick : Machine
  divide : Machine
def Charges.size (a : Charges) := a.precision+a.sampleCap+a.verifyCap+a.commit.cost+a.sim.cost+
  a.response.cost+a.project.cost+a.verify.cost+a.pick.cost+a.divide.cost
private noncomputable def cost (a : Charges) :=
  (SigmaVectorContinuation.machine 3 a.precision a.sampleCap a.commit).cost+
    (SigmaVectorContinuation.machine 3 a.precision a.sampleCap a.sim).cost+a.response.cost+
    (a.project.andThenLin (RevocationTree.Batch.machine a.verify SigmaShares.verdict.M a.verifyCap 2 0)).cost+
    (a.pick.andThenLin a.divide).cost
private theorem poly : Poly Charges.size cost := by
  let P := Poly Charges.size
  have t : P Charges.precision := linear (fun a => by unfold Charges.size;omega)
  have c : P Charges.sampleCap := linear (fun a => by unfold Charges.size;omega)
  have v : P Charges.verifyCap := linear (fun a => by unfold Charges.size;omega)
  have C : P (fun a => a.commit.cost) := linear (fun a => by unfold Charges.size;omega)
  have S : P (fun a => a.sim.cost) := linear (fun a => by unfold Charges.size;omega)
  have R : P (fun a => a.response.cost) := linear (fun a => by unfold Charges.size;omega)
  have J : P (fun a => a.project.cost) := linear (fun a => by unfold Charges.size;omega)
  have V : P (fun a => a.verify.cost) := linear (fun a => by unfold Charges.size;omega)
  have X : P (fun a => a.pick.cost) := linear (fun a => by unfold Charges.size;omega)
  have I : P (fun a => a.divide.cost) := linear (fun a => by unfold Charges.size;omega)
  have batch := ConversationQueue.batch_poly _ (fun _ => SigmaShares.verdict.M) _ _ _ V
    (const _) v (const 2) (const 0)
  have check := (((const 500000).mul J).mul batch).of_le (fun a =>
    Machine.cost_andThenLin_le_mul a.project (RevocationTree.Batch.machine a.verify SigmaShares.verdict.M a.verifyCap 2 0))
  have extract := (((const 500000).mul X).mul I).of_le (fun a => Machine.cost_andThenLin_le_mul a.pick a.divide)
  obtain ⟨K,h⟩ := SigmaVectorContinuation.uniform_cost
  have p := ((const K).mul (c.add (const 1))).mul (((t.mul (const 3)).add (const 1)).pow 4)
  have cs := (p.mul C).of_le (fun a => h 3 a.precision a.sampleCap a.commit)
  have ss := (p.mul S).of_le (fun a => h 3 a.precision a.sampleCap a.sim)
  exact (((cs.add ss).add R).add check).add extract

theorem uniform_five : ∃ K d : ℕ, ∀ {q t : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G} (P : Arithmetic (q:=q) g t) (E : Ops (q:=q) g),
    (proposer P).cost+(ElGamalBitMachines.simulator P).cost+P.responseEval.cost+(verifier E).cost+(extractor E).cost ≤
      K*(t+P.cap+E.cap+P.commitEval.cost+P.simEval.cost+P.responseEval.cost+E.project.cost+
        E.verify.cost+E.pick.cost+E.divide.cost+1)^d := by
  obtain ⟨K,d,h⟩ := poly
  refine ⟨K,d,?_⟩
  intro q t _ G _ _ _ _ g P E
  exact h ⟨t,P.cap,E.cap,P.commitEval,P.simEval,P.responseEval,E.project,E.verify,E.pick,E.divide⟩

end Foundations.ElGamalBitChecks
