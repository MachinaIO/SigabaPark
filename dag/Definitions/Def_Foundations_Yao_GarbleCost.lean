import Definitions.Def_Foundations_Yao_EvalCost
import Definitions.Def_Foundations_Yao_GarbleMachine

/-! Uniform complexity of the complete garbler, and combined correctness and
uniform cost for the five-algorithm implementation. -/

set_option maxHeartbeats 4000000
namespace Foundations.Yao.GarbleCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling EvalCost

theorem garbler : Poly (fun a => (GarbleMachine.machine a.p a.k a.κ a.ι a.M).cost) := by
  obtain ⟨s,i,g,o,k,κ,ι,M,w,n,pW,pw,cb,pb,b,r⟩ := baseBounds
  let B := fun a : Args => EvalMachine.fieldBound a.p a.k a.κ a.ι
  change Poly B at b
  have pair : Poly (fun a => Select.pairLen (a.κ+1)) := by
    unfold Select.pairLen
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have cc : Poly (fun a => coinCount a.p a.κ) := by
    unfold coinCount
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have coin : Poly (fun a => (garbleCoinsM a.p a.κ).cost) := by
    apply below (fun a => cost_garbleCoinsM a.p a.κ)
    unfold coinInputBound
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have bank : Poly (fun a => (GarbleBank.machine a.p a.κ).cost) := by
    apply below (fun a => GarbleBank.cost_machine a.p a.κ)
    simp only [GarbleBank.count_core,GarbleBank.bound,GarbleBank.bankSize]
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have prep : Poly (fun a => (GarblePrep.machine a.p a.κ a.ι (B a) (EvalMachine.pw a.k a.κ a.ι)).cost) := by
    apply below (fun a => GarblePrep.cost_machine a.p a.κ a.ι (B a) (EvalMachine.pw a.k a.κ a.ι))
    simp only [GarblePrep.gateCount,GarblePlan.pairBits,GateRoute.count_gate,GarbleJob.count_queue]
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have group : Poly (fun a => (GroupTables.machine (a.κ+1) a.p.gates (B a)).cost) := by
    apply below (fun a => GroupTables.cost_machine (a.κ+1) a.p.gates (B a))
    unfold GroupTables.tableBits
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have batch : Poly (fun a => (GarbleBatch.machine a.p a.k a.κ a.ι (B a) a.M).cost) := by
    apply below (fun a => MaskLoop.cost_machine_le (RowMachine.machine a.M a.k a.κ a.ι)
      (GroupTables.machine (a.κ+1) a.p.gates (B a)) (GarbleBatch.batchBound a.p (B a)) (4*a.p.gates))
    unfold MaskLoop.rotateClock unfrT MLoop.appTime GarbleBatch.batchBound
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  have pack : Poly (fun a => (GarblePack.machine a.p (Select.pairLen (a.κ+1)) (GarblePack.packBound a.p a.κ)).cost) := by
    apply below (fun a => GarblePack.cost_machine a.p (Select.pairLen (a.κ+1)) (GarblePack.packBound a.p a.κ))
    simp only [GarblePack.count_core,GarblePack.inputPairBits]
    repeat' (first | with_reducible assumption | with_reducible exact EvalCost.constP _ | with_reducible apply EvalCost.maxP |
      with_reducible apply EvalCost.powP | with_reducible apply EvalCost.addP | with_reducible apply EvalCost.mulP)
  exact compP coin (compP bank (compP prep (compP batch pack)))

noncomputable def impl (p : Params) (k κ ι : ℕ) (prf : Impl PRF.sig) : Impl sig :=
  let M := prf.machine PRF.Alg.eval
  implCore p κ (GarbleMachine.machine p k κ ι M) (EvalMachine.machine p k κ ι M)
    (EvalMachine.deterministic_machine p k κ ι M (prf.deterministic PRF.Alg.eval rfl))

theorem laws {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf) :
    LawsC p ι κ F (impl p k κ ι prf) :=
  lawsC_implCore p ι κ F _ _ (EvalMachine.deterministic_machine _ _ _ _ _ (prf.deterministic PRF.Alg.eval rfl)) (fun f hf => GarbleMachine.run_garble hc hw f hf)
    (fun f hf ρ x hx => EvalMachine.run_eval hc hw f hf ρ x hx)

theorem uniform : ∃ C e : ℕ, ∀ (p : Params) (k κ ι : ℕ) (prf : Impl PRF.sig),
    Garbling.cost (impl p k κ ι prf) ≤
      C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^e*(PRF.cost prf)^e := by
  obtain ⟨K,d,ha⟩ := AssemblyCost.cost_implCore_uniform
  have hs : Poly (fun a => AssemblyCost.size a.p a.κ) :=
    varP fun a => (show AssemblyCost.size a.p a.κ ≤ EvalCost.size a by unfold AssemblyCost.size EvalCost.size;omega).trans (size_le a)
  have hp := EvalCost.addP (EvalCost.addP garbler evaluator) (EvalCost.mulP (EvalCost.constP K) (EvalCost.powP d hs))
  obtain ⟨C,e,h⟩ := hp
  refine ⟨C,e,?_⟩
  intro p k κ ι prf
  let M := prf.machine PRF.Alg.eval
  let A : Args := ⟨p,k,κ,ι,M⟩
  apply (ha p κ (GarbleMachine.machine p k κ ι M) (EvalMachine.machine p k κ ι M) (EvalMachine.deterministic_machine _ _ _ _ _ (prf.deterministic PRF.Alg.eval rfl))).trans
  simpa only [A,Z,EvalCost.size,M,Nat.mul_pow,Nat.mul_assoc,PRF.cost,Machine.cost] using h A

end Foundations.Yao.GarbleCost
