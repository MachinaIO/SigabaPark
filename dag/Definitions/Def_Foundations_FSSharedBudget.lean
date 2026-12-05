import Definitions.Def_Foundations_FSSharedExecution
import Definitions.Def_Foundations_FSUniformPorts
import Definitions.Def_Foundations_FSHonestProofBudget

/-! Parameter-uniform polynomial cost of the closed adaptive FS simulator.
The measure charges the admission machine, the underlying special-HVZK simulator,
the outer attacker, and the public framing and oracle widths. -/
namespace Foundations.FSSharedBudget
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol
open ElGamalM GlueP GGMHM FSSharedRoutes FSSharedDispatcher FSSharedExecution
open MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open FSMixedWidthProof

private theorem normalize_cost (H : ℕ) : (FSMixedWidthProof.normalize H).cost≤normBound H := by
  have a : (pad H).M.cost≤KM*(100*(4*H+3))^2 := by
    apply (pad H).cost.trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [pad,route,padExpr,tuple,lit,field,slice,framed,cat];omega
  have b : (SigmaVariablePacket.machine H).cost≤KM*(200*(H+1))^2 := by
    apply (cost_parseM_le _ (SigmaVariablePacket.shape H).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [SigmaVariablePacket.core,SigmaVariablePacket.good,SigmaVariablePacket.bad,frmL,nop,pcount,pcount_rdN,pcount_frmN];omega
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)

theorem sample_price (M : Machine) (n h : ℕ) :
    (sample M n h).cost≤sampleBound M.cost n h := by
  have a : (FSSimPacket.headM n h).cost≤headBound n h := by
    apply (cost_parseCM_le _ _ (FSSimPacket.shape ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [headBound,FSSimPacket.code,pcount,pcount_frmL,FSSimPacket.room];omega
  have b := Carry.cost_onFirst_le M (FSSimPacket.room n)
  have c : (FSSimPacket.sampler M n h).cost ≤ 500000*headBound n h*(Carry.onFirstFactor (FSSimPacket.room n)*M.cost) :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)
  have t : M.time≤M.cost := Nat.le_add_right ..
  have d : (FSMixedWidthProof.normalize (M.time+h)).cost≤normBound (M.cost+h) :=
    (normalize_cost _).trans (by unfold normBound;gcongr)
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ c) d)

structure Inputs where
  params : ROM.Word
  p : SigmaProtocol.Params
  I : SigabaNeo.Impl SigmaProtocol.sig
  C : Machine
  h : ROM.Params
  n : ℕ
  A : Machine 2
def pw (i : Inputs) := i.params
noncomputable def size (i : Inputs) := i.A.cost+i.C.cost+(i.I.machine Alg.simulate).cost+(pw i).length+i.n+i.p.chalLen+i.h.maxInput+i.h.outLen
abbrev B := Poly size
local macro "prices" : tactic => `(tactic| (with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow))
private theorem dimA : B fun i => i.A.cost := linear (by intro;unfold size;omega)
private theorem dimC : B fun i => i.C.cost := linear (by intro;unfold size;omega)
private theorem dimS : B fun i => (i.I.machine Alg.simulate).cost := linear (by intro;unfold size;omega)
private theorem dimW : B fun i => (pw i).length := linear (by intro;unfold size;omega)
private theorem dimN : B Inputs.n := linear (by intro;unfold size;omega)
private theorem dimH : B fun i => i.p.chalLen := linear (by intro;unfold size;omega)
private theorem dimX : B fun i => i.h.maxInput := linear (by intro;unfold size;omega)
private theorem dimL : B fun i => i.h.outLen := linear (by intro;unfold size;omega)
private theorem dimT : B fun i => i.A.time := dimA.of_le (by intro;unfold Machine.cost;omega)
private noncomputable abbrev M (i : Inputs) := tape i.p i.I i.n
private theorem sam : B fun i => (M i).cost := by
  have sb : B fun i => sampleBound (i.I.machine Alg.simulate).cost i.n i.p.chalLen := by
    have n := dimN;have h := dimH;have m := dimS
    unfold sampleBound headBound normBound FSSimPacket.room Carry.onFirstFactor
    prices
  exact sb.of_le (fun i => sample_price (i.I.machine Alg.simulate) i.n i.p.chalLen)
private theorem stime : B fun i => (M i).time := sam.of_le (by intro;apply Machine.time_le_cost)
private noncomputable abbrev cap (i : Inputs) := room (FSSharedSpace.stride i.A.time i.n (M i).time) i.A.time
private theorem capacity : B cap := by
  have t := dimT;have n := dimN;have h := stime
  unfold cap room FSSharedSpace.stride
  prices
open FSUniformPorts
private abbrev Gates := Gate size
private theorem simG : Gates fun i n => box (FSSharedProofPort.host (M i) n) := by
  intro v hv
  apply Poly.of_le _ (fun i => FSSharedProofPort.price (M i) (v i))
  have h := sam;have t := stime
  unfold Carry.onFirstFactor FSSharedProofPort.installBudget FSStatementSimulator.limit;prices
private theorem proofG : Gates fun i n => proofPort (pw i) i.C (M i) n := by
  apply compose
  · intro v hv;simp only [exchange,route,exchangeExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  apply compose (g:=fun i => choices (pw i) (M i)) (assemble (f:=fun i => box i.C) dimC)
  unfold choices
  apply compose
  · intro v hv;have hp := dimW
    simp only [admitArgs,route,admitArgsExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  exact branch passed (closeG simG)
private theorem hashG : Gates fun i n => publicPort i.h i.A.time n := publicGate dimT dimX dimL
private noncomputable abbrev F (i : Inputs) := rawPlan (pw i) i.p i.I i.C i.h i.n i.A.time
private theorem localCost (o : Fin 2) : B fun i => ((F i o).before).cost := by
  fin_cases o
  · exact (proofG cap capacity).of_le (fun _ => Stage.cost _)
  · exact (hashG cap capacity).of_le (fun _ => Stage.cost _)
theorem uniform : ∃ K d : ℕ,∀ i : Inputs, (ROMStatefulDriver.machine (F i) i.A 0 (state empty)).cost≤K*(size i+1)^d := by
  change B _
  apply FSUniformPorts.driver dimA
  have piece (j : Fin 2) : B fun i => (ROMStatefulDriver.headM (F i) j).cost+(ROMStatefulDriver.tailM (F i) j).cost := by
    apply (normalized (localCost j)).add
    apply normalized
    fin_cases j
    · exact (proofG cap capacity).of_le (fun _ => Stage.cost _)
    · exact (hashG cap capacity).of_le (fun _ => Stage.cost _)
  exact piece

end Foundations.FSSharedBudget
