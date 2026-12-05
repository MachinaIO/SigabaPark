import Definitions.Def_Foundations_SigmaAdaptiveTranspose
import Definitions.Def_Foundations_SigmaOrRawOpen

namespace Foundations.SigmaAdaptiveSweep
open SigabaNeo SigabaNeo.Tape Cslib IDNamedFork SigmaReplayTapeLayout SigmaAdaptiveStop
open SigmaAdaptiveSchedule (Config limits saved sizes cap)
open SigmaAdaptiveBatchInput (cols packet)
abbrev Word := List Bool
noncomputable def probe (c : Config) := SigmaReplayFixedWidth.backend c.i.B (SigmaAdaptiveProbe.machine (limits c))
noncomputable def fieldBound (c : Config) := (probe c).time+(SigmaAdaptiveSchedule.stage c).bound+cap c+1
noncomputable def tail (c : Config) (N : ℕ) := (SigmaAdaptiveTranspose.stage c).M.andThenLin (SigmaAdaptiveBatch.machine c.i N c.h)
noncomputable def machine (c : Config) (N : ℕ) := (SigmaAdaptiveSchedule.stage c).M.andThenLin
  (RevocationTree.Batch.machine (probe c) (tail c N) (fieldBound c) (c.i.g+1) 4)
theorem one (c : Config) (b : Word) (v : Fin c.i.B → C c.h) (k : Fin (c.i.g+1)) (cg : b.length=c.i.g) :
    (probe c).run (SigmaAdaptiveProbeMark.raw (limits c) c.x b v k.val)=PMF.pure (List.ofFn fun j => cols c.A c.x b v c.i.g j k) := by
  have fit : (IDPairLoader.outer (b.take k.val) c.x).length ≤ (limits c).N := by simp [IDPairLoader.outer,limits,cg];omega
  have ex : (SigmaAdaptiveProbe.machine (limits c)).run (SigmaAdaptiveProbeMark.raw (limits c) c.x b v k.val)=
      PMF.pure (unary (min c.i.B (evaluate c.A c.x (b.take k.val) v).2.length)) := SigmaAdaptiveProbe.run (limits c) c.x _ v fit
  rw [probe,SigmaReplayFixedWidth.run,ex,PMF.pure_map]
  apply congrArg PMF.pure
  apply List.ext_getElem
  · simp [SigmaReplayFixedWidth.size]
  · intro j hj hk
    have jB : j < c.i.B := by simpa using hk
    simp only [SigmaReplayFixedWidth.norm,SigmaReplayFixedWidth.wiresAt,List.getElem_map,List.getElem_range,RSAHashWires.read,
      SigmaOrRawOpen.selector,List.getElem_ofFn,SigmaAdaptiveBatchInput.cols,marked,limits]
    by_cases h : j<(evaluate c.A c.x (b.take k.val) v).2.length
    · simp [jB,h,List.getElem?_eq_getElem h]
    · simp [h,List.getElem?_eq_none (by omega : (evaluate c.A c.x (b.take k.val) v).2.length≤j)]
theorem calls (M : Machine) {α : Type} (ks : List α) (req rep : α → Word)
    (law : ∀ k,M.run (req k)=PMF.pure (rep k)) :
    RevocationTree.Batch.allCalls M (ks.map req)=PMF.pure (ks.map rep) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [RevocationTree.Batch.allCalls,law,ih]
theorem sweep (c : Config) (N : ℕ) (coins : Word) (v : Fin c.i.B → C c.h) (f r : Word)
    (cg : coins.length=c.i.g) (sz : (saved coins (full v) f r).map List.length=sizes c) :
    (machine c N).run (encodeTuple (saved coins (full v) f r))=
      (SigmaAdaptiveBatch.machine c.i N c.h).run (encodeTuple [coins,full v,full (cols c.A c.x coins v c.i.g),f,r]) := by
  let z := saved coins (full v) f r
  let xs := (List.range (c.i.g+1)).map (SigmaAdaptiveProbeMark.raw (limits c) c.x coins v)
  let p := cols c.A c.x coins v c.i.g
  let vs := SigmaAdaptiveTranspose.columns c p
  have start : (SigmaAdaptiveSchedule.stage c).M.run (encodeTuple z)=PMF.pure (encodeTuple (xs++z)) :=
    SigmaAdaptiveSchedule.run c coins v f r sz
  have room := IDHostPacket.size_of_support (SigmaAdaptiveSchedule.stage c) (encodeTuple z) (encodeTuple (xs++z)) (by rw [start];simp)
  have each (w : Word) (hw : w∈xs++z) : w.length≤fieldBound c := by
    have := (Cascade.PacketRoute.field_len _ _ hw).trans room
    unfold fieldBound;omega
  let req := fun k : Fin (c.i.g+1) => SigmaAdaptiveProbeMark.raw (limits c) c.x coins v k.val
  let rep := fun k : Fin (c.i.g+1) => List.ofFn fun j => p j k
  have xx : xs=List.ofFn req := by
    apply List.ext_getElem
    · simp [xs]
    · intro k hl hr;simp only [xs,List.getElem_map,List.getElem_range,List.getElem_ofFn,req]
  have batches : RevocationTree.Batch.allCalls (probe c) xs=PMF.pure vs := by
    have eq := calls (probe c) (List.ofFn id) req rep (fun k => one c coins v k cg)
    simpa only [xx,List.map_ofFn,Function.comp_id,vs,SigmaAdaptiveTranspose.columns,rep] using eq
  have rotate := RevocationTree.Batch.run_machine (probe c) (tail c N) (fieldBound c) xs z (by unfold fieldBound;omega) each
  rw [show xs.length=c.i.g+1 by simp [xs],show z.length=4 from rfl,batches,PMF.pure_bind] at rotate
  rw [machine,Machine.run_andThenLin,start,PMF.pure_bind,rotate,tail,Machine.run_andThenLin,
    SigmaAdaptiveTranspose.run c coins (full v) f r p sz,PMF.pure_bind]
end Foundations.SigmaAdaptiveSweep
