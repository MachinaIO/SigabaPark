import Definitions.Def_Foundations_OPRFReceiverRun
import Definitions.Def_Foundations_OPRFReceiverBudget

/-! # Cost of assembling the three-channel receiver
The polynomial charges initialization, both arithmetic processors, input routing
and the public size limits. Every virtual clock and physical call contributes
to the assembled machine's cost. -/
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace Foundations.OPRFReceiverMachineCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GQCost MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires OPRFReceiverAssembly OPRFReceiverSetup OPRFReceiverArithmetic
structure Inputs where
  k : ℕ
  w : ℕ
  p : ℕ
  q : ℕ
  g : ℕ
  u : ℕ
  bits : ℕ
  L : ℕ

noncomputable def components (i : Inputs) :=
  let P := processors i.k i.w i.p i.q i.g i.u
  (init i.k i.w i.q i.bits).M.cost + (P 0).cost + (P 1).cost +
    (pickup i.k i.w).M.cost + i.k + i.w + i.L

private theorem submitCost {n : ℕ} (M : Machine n) (L : ℕ) :
    (OutQ.outQuery (ThresholdOracleClock.machine M) L).cost ≤
      (L+29)*(2*(M.cost+2)^2*M.cost) := by
  have h : M.time ≤ M.cost := Nat.le_add_right _ _
  exact (OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ ((ThresholdOracleClock.cost _).trans (by gcongr)))

private structure Parts where
  initM : Machine
  procs : Fin 2 → Machine
  readM : Machine
  k : ℕ
  w : ℕ
  L : ℕ

private def scale (i : Parts) := i.initM.cost + (i.procs 0).cost + (i.procs 1).cost + i.readM.cost + i.k + i.w + i.L

private noncomputable def sub {n : ℕ} (M : Machine n) (L : ℕ) := OutQ.outQuery (ThresholdOracleClock.machine M) L

private theorem comp {n : ℕ} (M : Parts → Machine n) (L : Parts → ℕ)
    (a : Poly scale (fun i => (M i).cost)) (b : Poly scale L) :
    Poly scale (fun i => (sub (M i) (L i)).cost) :=
  ((b.add (const 29)).mul (((const 2).mul ((a.add (const 2)).pow 2)).mul a)).of_le fun i => submitCost (M i) (L i)

private noncomputable def partsDriver (i : Parts) := sub (sub i.readM (i.procs 0).time) (i.procs 1).time

private theorem assemble : Poly scale (fun i => (sub (ThresholdGSPrivateMachine.machine i.initM i.procs (partsDriver i) i.k i.w) i.L).cost) := by
  have a : Poly scale (fun i => i.initM.cost) := linear (by intro i; unfold scale; omega)
  have b : Poly scale (fun i => (i.procs 0).cost) := linear (by intro i; unfold scale; omega)
  have c : Poly scale (fun i => (i.procs 1).cost) := linear (by intro i; unfold scale; omega)
  have r : Poly scale (fun i => i.readM.cost) := linear (by intro i; unfold scale; omega)
  have k : Poly scale Parts.k := linear (by intro i; unfold scale; omega)
  have w : Poly scale Parts.w := linear (by intro i; unfold scale; omega)
  have l : Poly scale Parts.L := linear (by intro i; unfold scale; omega)
  have p := comp (fun i => i.readM) _ r (b.of_le (fun i => (i.procs 0).time_le_cost))
  have drv := comp (fun i => sub i.readM (i.procs 0).time) _ p (c.of_le (fun i => (i.procs 1).time_le_cost))
  obtain ⟨K,d,h⟩ := ThresholdGSPrivateCost.uniform
  refine comp _ _ ?_ l
  exact ((const K).mul (((((((a.add b).add c).add drv).add k).add w).add (const 1)).pow d)).of_le
    fun i => h ⟨i.initM,i.procs,partsDriver i,i.k,i.w⟩

theorem total : ∃ K d : ℕ,∀ i : Inputs,
    (OPRFReceiverAssembly.machine i.k i.w i.p i.q i.g i.u i.bits i.L).cost ≤ K*(components i+1)^d := by
  obtain ⟨K,d,h⟩ := assemble
  exact ⟨K,d,fun i => h ⟨(init i.k i.w i.q i.bits).M,processors i.k i.w i.p i.q i.g i.u,
    (pickup i.k i.w).M,i.k,i.w,i.L⟩⟩

end Foundations.OPRFReceiverMachineCost
