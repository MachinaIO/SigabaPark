import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! # Cost and output bounds for arithmetic pipelines -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

theorem width_room : K.width ≤ room K := by unfold room base; omega
theorem op_room (op : Op) (args : List Word) : (operation M t K.scalar op args).length ≤ room K := by
  cases op <;> first
    | exact (K.xwidth _).trans (width_room K)
    | exact (K.vwidth _).trans (width_room K)
    | exact (K.swidth _).trans (width_room K)
    | simp [operation,encBit,room,base]; omega

def operandCost := operationsCost K + routeK*(t*n+1)^4

/-- One common factor for all compiled stages, including the length guard. -/
def factor := 1 + charge (room K) (operandCost K) + 500000*(routeK*(room K+1)^4) +
  500000*(routeK*(base K+1)^4)

theorem final_cost (R : Move (cap (room K))) (hw : R.block.weight ≤ 100) :
    (router R.block).cost ≤ factor K := (TDFExchange.cost_router _ hw).trans (by unfold factor; omega)
theorem chain_cost {a : ℕ} (R : Move (cap (room K))) (op next : Machine)
    (hw : R.block.weight ≤ 100) (ho : op.cost ≤ operandCost K) (hn : next.cost ≤ factor K ^ a) :
    (stage (room K) R op next).cost ≤ factor K ^ (a+1) := by
  rw [pow_succ']
  exact (cost_stage _ _ _ _ _ hw ho).trans (Nat.mul_le_mul (by unfold factor; omega) hn)

theorem stage_point (b : ℕ) (R : Move (cap b)) (op next : Machine) (x arg v : Word)
    (saved : List Word) (hr : (router R.block).run x = PMF.pure (encodeTuple (arg::saved)))
    (ha : op.run arg = PMF.pure v) (hl : (encodeTuple (arg::saved)).length ≤ cap b) :
    (stage b R op next).run x = next.run (encodeTuple (v::saved)) := by
  rw [stage,Machine.run_andThenLin,hr,PMF.pure_bind,Machine.run_andThenLin,Prog.encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by simpa only [Prog.encodeTuple_cons] using hl),ha,PMF.pure_map,
    PMF.pure_bind,Prog.encodeTuple_cons v]

end Foundations.LinearSigma.Generic
