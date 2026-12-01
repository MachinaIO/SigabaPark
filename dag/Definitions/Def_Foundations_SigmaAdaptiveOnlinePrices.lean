import Definitions.Def_Foundations_SigmaAdaptiveOnline
import Definitions.Def_Foundations_SigmaAdaptiveScheduleCost
import Definitions.Def_Foundations_SigmaAdaptiveTransposeCost
import Definitions.Def_Foundations_SigmaAdaptiveProbeCost
import Definitions.Def_Foundations_SigmaAdaptiveBatchCost

namespace Foundations.SigmaAdaptiveOnlineCost
open SigabaNeo Cslib ShamirRoot MerkleBounds RSAHashStages
open SigmaAdaptiveSchedule (Config cap sizes limits)
def size (c : Config) := SigmaAdaptiveQueueCost.size c.i+c.A.cost+c.x.length+c.h
abbrev P := Poly size
local macro "coord" : tactic => `(tactic| (apply linear; intro c; unfold size SigmaAdaptiveQueueCost.size; omega))
theorem g : P (fun c => c.i.g) := by coord
theorem n : P (fun c => c.i.n) := by coord
theorem b : P (fun c => c.i.B) := by coord
theorem h : P Config.h := by coord
theorem r : P (fun c => c.i.record) := by coord
theorem x : P (fun c => c.x.length) := by coord
theorem a : P (fun c => c.A.cost) := by coord
theorem queue : P (fun c => SigmaAdaptiveQueueCost.size c.i) := linear (by intro c;unfold size;omega)
local macro "arithmetic" : tactic => `(tactic|
  repeat' first | with_reducible assumption | with_reducible exact g | with_reducible exact n | with_reducible exact b |
    with_reducible exact h | with_reducible exact r | with_reducible exact x | with_reducible exact a |
    with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
theorem capP : P cap := by
  change Poly size (fun c => cap c)
  simp only [cap,sizes,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  arithmetic
theorem outP : P SigmaAdaptiveOnline.budget := by
  change Poly size (fun c => SigmaAdaptiveOnline.budget c)
  simp only [SigmaAdaptiveOnline.budget,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  arithmetic
theorem prepareP : P (fun c => (SigmaAdaptiveSchedule.stage c).bound) := by
  have cap := capP
  have w : P (fun c => (SigmaAdaptiveSchedule.wire c (SigmaAdaptiveSchedule.cap c)).bound) := by
    apply Poly.of_le _ SigmaAdaptiveScheduleCost.writer
    simp only [SigmaAdaptiveScheduleCost.longest,SigmaAdaptiveScheduleCost.argBound,SigmaAdaptiveScheduleCost.bankBound,SigmaAdaptiveScheduleCost.blockBound]
    arithmetic
  simp only [SigmaAdaptiveSchedule.stage,Cascade.PacketRoute.route,List.length_cons,List.length_nil]
  arithmetic
theorem transposeP : P (fun c => (SigmaAdaptiveTranspose.stage c).bound) := by
  have inBytes : P (fun c => bytes (SigmaAdaptiveTranspose.widths c)) := by
    simp only [SigmaAdaptiveTransposeCost.bytesB];arithmetic
  have outBytes : P (fun c => RSAHashWires.width (bytes (SigmaAdaptiveTranspose.widths c)) (SigmaAdaptiveTranspose.widths c) (SigmaAdaptiveTranspose.wire c)) := by
    apply Poly.of_le _ SigmaAdaptiveTransposeCost.wireB
    arithmetic
  exact GQCost.wire inBytes outBytes
theorem projected : P (fun c => IDCompiledCost.size (limits c)) := by
  simp only [limits,IDCompiledCost.size]
  arithmetic
theorem probeP : P (fun c => (SigmaAdaptiveSweep.probe c).cost) := by
  have p := SigmaOrRawClockRules.substitute (z:=size) (sz:=IDCompiledCost.size)
    (fun i => (SigmaAdaptiveProbe.machine i).cost) limits SigmaAdaptiveProbeCost.uniform projected
  obtain ⟨K,d,hk⟩ := SigmaReplayFixedWidth.uniform
  exact ((MerkleBounds.const K).mul (((b.add p).add (MerkleBounds.const 1)).pow d)).of_le
    (fun c => hk c.i.B (SigmaAdaptiveProbe.machine (limits c)))
end Foundations.SigmaAdaptiveOnlineCost
