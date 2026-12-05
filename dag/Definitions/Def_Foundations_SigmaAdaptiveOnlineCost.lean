import Definitions.Def_Foundations_SigmaAdaptiveOnlinePrices

namespace Foundations.SigmaAdaptiveOnlineCost
open SigabaNeo Cslib ShamirRoot MerkleBounds
open SigmaAdaptiveSchedule (Config)
open SigmaOrRawClockRules
theorem bat {I : Type} {z : I → ℕ} (M Q : I → Machine) (F K t : I → ℕ) (a : Poly z (fun x => (M x).cost)) (b : Poly z (fun x => (Q x).cost))
    (f : Poly z F) (n : Poly z K) (l : Poly z t) : Poly z (fun x => (RevocationTree.Batch.machine (M x) (Q x) (F x) (K x) (t x)).cost) := by
  let cap := fun x => RevocationTree.Batch.capacity (F x) (K x+t x)
  have hc : Poly z cap := (n.add l).mul (((MerkleBounds.const 2).mul f).add (MerkleBounds.const 1))
  have rot : Poly z (fun x => (RevocationTree.Batch.rotate (cap x)).cost) :=
    ((MerkleBounds.const _).mul ((((MerkleBounds.const 16).mul hc).add (MerkleBounds.const 20)).pow 2)).of_le (fun _ => RevocationTree.Batch.rotate_cost ..)
  apply Poly.of_le _ (fun x : I => RevocationTree.Batch.machine_cost (M x) (Q x) (F x) (K x) (t x))
  apply Poly.mul _ (a.pow 6)
  exact ((MerkleBounds.const _).mul (((((hc.add n).add rot).add b).add (MerkleBounds.const 1)).pow 8)).of_le (fun _ => GGMHM.loopC_le ..)
theorem uniform : ∃ K d : ℕ,∀ c : Config,(SigmaAdaptiveOnline.machine c).cost≤K*(size c+1)^d := by
  let cfg := fun c : Config => (⟨c.i,SigmaAdaptiveOnline.budget c,c.h⟩ : SigmaAdaptiveBatchCost.Args)
  let back := fun c : Config => SigmaAdaptiveBatch.machine c.i (SigmaAdaptiveOnline.budget c) c.h
  let mid := fun c : Config => SigmaAdaptiveSweep.tail c (SigmaAdaptiveOnline.budget c)
  have cz : P (fun c => SigmaAdaptiveBatchCost.size (cfg c)) := (queue.add outP).add h
  have q := substitute (z:=size) (sz:=SigmaAdaptiveBatchCost.size) (fun j => (SigmaAdaptiveBatch.machine j.i j.N j.h).cost)
    cfg SigmaAdaptiveBatchCost.uniform cz
  have t := chain (z:=size) (fun c => (SigmaAdaptiveTranspose.stage c).M) back
    (stageCost (z:=size) SigmaAdaptiveTranspose.stage transposeP) q
  have ft : P (fun c => (SigmaAdaptiveSweep.probe c).time) := probeP.of_le (fun c => (SigmaAdaptiveSweep.probe c).time_le_cost)
  have field : P SigmaAdaptiveSweep.fieldBound := ((ft.add prepareP).add capP).add (MerkleBounds.const 1)
  let loop := fun c : Config => RevocationTree.Batch.machine (SigmaAdaptiveSweep.probe c) (mid c) (SigmaAdaptiveSweep.fieldBound c) (c.i.g+1) 4
  have loopP := bat (z:=size) SigmaAdaptiveSweep.probe mid SigmaAdaptiveSweep.fieldBound (fun c => c.i.g+1) (fun _ => 4)
    probeP t field (g.add (MerkleBounds.const 1)) (MerkleBounds.const 4)
  exact chain (z:=size) (fun c => (SigmaAdaptiveSchedule.stage c).M) loop (stageCost (z:=size) SigmaAdaptiveSchedule.stage prepareP) loopP
end Foundations.SigmaAdaptiveOnlineCost
