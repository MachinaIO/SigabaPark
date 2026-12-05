import Definitions.Def_Foundations_FSAdaptiveConversationPort
import Definitions.Def_Foundations_FSAdaptiveServiceBudget
import Definitions.Def_Foundations_FSPacketBudgets

/-! # Uniform cost of a checked transcript-generating ROM verifier port
The whole local proof request includes the checker, transcript generator,
the saved statement, the simulator table, and the resume/rollback gates.
The clock of the assembled proof procedure bounds its untrusted raw output. -/
namespace Foundations.FSAdaptiveConversationBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM
open FSAdaptiveConversationPort Cascade.PacketRoute Yao.PrepWriter MerkleBounds
structure Args where
  checker : Machine
  transcript : Machine
  n : ℕ
def size (a : Args) := a.checker.cost+a.transcript.cost+a.n
private theorem head (n : ℕ) : (FSHVZKPivotTape.head n).cost≤KM*(10000*(n+1))^2 := by
  apply (cost_parseM_le _ (FSHVZKPivotTape.flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have w := (FSHVZKPivotTape.emit n).count 0
  simp only [pow_zero,Nat.reduceAdd] at w
  simp [FSHVZKPivotTape.B,FSHVZKPivotTape.code,pcount,pcount_rdN]
  simp [FSHVZKPivotTape.emit,field,slice,lit,cat,tuple,framed] at w ⊢
  omega
private theorem gate (n : ℕ) : (FSHVZKPivotTape.gate n).M.cost≤KM*(10000*(n+1))^2 := by
  apply (FSHVZKPivotTape.gate n).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [FSHVZKPivotTape.gate,FSHVZKPivotTape.B,FSHVZKPivotTape.gateW,route,blank,tuple,field,slice,cat,framed,lit];omega
private theorem flat (n : ℕ) : (route (B n) [1,2] (flatten (B n))).M.cost≤KM*(10000*(B n+1))^2 := by
  apply (route ..).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [route,flatten,cat,framed,field,slice];omega
private theorem flipCost (n : ℕ) : (FSAdaptiveConversationPort.flip n).M.cost≤KM*(10000*(B n+1))^2 := by
  apply (FSAdaptiveConversationPort.flip n).cost.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [FSAdaptiveConversationPort.flip,route,B,tuple,lit,field,slice,cat,framed];omega
private theorem price : Poly size (fun a =>
    let n := a.n+a.transcript.time
    let M := procedure a.transcript n
    (FSAdaptiveSimService.machine a.checker M (n+M.time)).cost) := by
  let P := Poly size
  have C : P (fun a => a.checker.cost) := linear (fun a => by unfold size;omega)
  have T : P (fun a => a.transcript.cost) := linear (fun a => by unfold size;omega)
  have base : P Args.n := linear (fun a => by unfold size;omega)
  let width (a : Args) := a.n+a.transcript.time
  have n : P width := base.add (T.of_le (fun a => a.transcript.time_le_cost))
  have N := (const 100).mul (n.add (const 1))
  have small := (const KM).mul (((const 10000).mul (n.add (const 1))).pow 2)
  have big := (const KM).mul (((const 10000).mul (N.add (const 1))).pow 2)
  have a := small.of_le (fun i => head (width i))
  have b := ((((const 4).mul N).add (const 15921400)).mul T).of_le (fun i => Carry.cost_onFirst_le i.transcript (B (width i)))
  have c := big.of_le (fun i => flat (width i))
  have d := small.of_le (fun i => gate (width i))
  have r : P (fun i => (FSHVZKResume.machine (width i)).cost) := by
    apply Poly.of_le _ (fun i => FSPacketBudgets.resumeCost (width i))
    unfold FSHVZKResume.width
    with_reducible repeat' first | exact n | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have g := big.of_le (fun i => flipCost (width i))
  have join (A B : Args → Machine) (x : P (fun i => (A i).cost)) (y : P (fun i => (B i).cost)) :
      P (fun i => ((A i).andThenLin (B i)).cost) := (((const 500000).mul x).mul y).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  have proc : P (fun i => (procedure i.transcript (width i)).cost) := join _ _ g (join _ _ (join _ _ a b) (join _ _ c (join _ _ d r)))
  have room := n.add (proc.of_le (fun i => (procedure i.transcript (width i)).time_le_cost))
  obtain ⟨K,e,le⟩ := FSAdaptiveServiceBudget.uniform
  exact ((const K).mul ((((C.add proc).add room).add (const 1)).pow e)).of_le (fun i => le ..)
theorem uniform : ∃ K d : ℕ,∀ (checker transcript : Machine) (n : ℕ),
    let N := n+transcript.time
    let M := procedure transcript N
    (FSAdaptiveSimService.machine checker M (N+M.time)).cost≤K*(checker.cost+transcript.cost+n+1)^d := by
  obtain ⟨K,d,le⟩ := price
  exact ⟨K,d,fun C T n => le ⟨C,T,n⟩⟩
end Foundations.FSAdaptiveConversationBudget
