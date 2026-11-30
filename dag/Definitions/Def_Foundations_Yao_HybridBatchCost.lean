import Definitions.Def_Foundations_Yao_HybridBatch
import Definitions.Def_Foundations_Yao_EvalCost

/-! Uniform cost of the successful seeded handler suffix, including both
nested machine loops, PRF normalization, and response serialization. -/
set_option maxHeartbeats 4000000
namespace Foundations.Yao.HybridBatchCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling EvalCost

local macro "cert" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible exact EvalCost.constP _
    | with_reducible apply EvalCost.maxP
    | with_reducible apply EvalCost.powP
    | with_reducible apply EvalCost.addP
    | with_reducible apply EvalCost.mulP)

theorem bounded : Poly (fun a => (HybridBatch.machine a.p a.k a.κ a.ι
    (HybridBatch.fieldBound a.p a.k a.κ a.ι) a.M).cost) := by
  obtain ⟨s,i,g,o,k,κ,ι,M,w,n,pW,pw,cb,pb,b,r⟩ := baseBounds
  change Poly (fun a => (PRF.paramsWord (prfParams a.k a.κ a.ι)).length) at pw
  have tm : Poly (fun a => a.M.time) := below (fun a => by change a.M.time ≤ a.M.cost;unfold Machine.cost;omega) M
  have bd : Poly (fun a => HybridBatch.fieldBound a.p a.k a.κ a.ι) := by
    unfold HybridBatch.fieldBound stepReplyBound;cert
  have row : Poly (fun a => (HybridRow.machine a.M a.k a.κ a.ι).cost) := by
    apply below (fun a => HybridRow.cost_machine a.M a.k a.κ a.ι)
    unfold HybridRow.budget HybridRow.finishBound MaskLoop.callBound MaskLoop.rotateClock unfrT MLoop.appTime
    cert
  have post : Poly (fun a => (HybridFinish.machine (a.κ+1) a.p.gates (HybridBatch.fieldBound a.p a.k a.κ a.ι)).cost) := by
    apply below (fun a => HybridFinish.cost_machine (a.κ+1) a.p.gates _)
    unfold GroupTables.tableBits;cert
  apply below (fun a => MaskLoop.cost_machine_le (HybridRow.machine a.M a.k a.κ a.ι)
    (HybridFinish.machine (a.κ+1) a.p.gates (HybridBatch.fieldBound a.p a.k a.κ a.ι))
    (HybridBatch.budget a.p.gates (HybridBatch.fieldBound a.p a.k a.κ a.ι)) (4*a.p.gates))
  unfold HybridBatch.budget MaskLoop.rotateClock unfrT MLoop.appTime;cert

theorem uniform : ∃ C d : ℕ, ∀ (p : Params) (k κ ι : ℕ) (g : Impl PRF.sig),
    (HybridBatch.machine p k κ ι (HybridBatch.fieldBound p k κ ι) (g.machine PRF.Alg.eval)).cost ≤
      C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^d*(PRF.cost g)^d := by
  obtain ⟨C,d,h⟩ := bounded
  exact ⟨C,d,fun p k κ ι g => by simpa only [Z,EvalCost.size,Nat.mul_pow,Nat.mul_assoc,PRF.cost,Machine.cost] using
    (h (⟨p,k,κ,ι,g.machine PRF.Alg.eval⟩ : Args))⟩

end Foundations.Yao.HybridBatchCost
