import Definitions.Def_Foundations_SigmaPendingCoupling

namespace Foundations.SigmaIndexedWitnessLaw
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaQueueShadow
open SigmaAdaptiveSchedule (Config)
open SigmaAdaptiveOnline (flags)
def entry (c : Config) (bits : Word) (v : Fin c.i.B → C c.h) {r : ℕ}
    (z : Fin c.i.B → C r) (f : Fin c.i.B → Bool) (j : Fin c.i.B) :=
  SigmaAdaptiveHandoff.rowOf c.i c.A c.x bits v j (f j) (SigmaIndexedRows.row v z j)
theorem coupled (c : Config) (r : ℕ) (bits rest : Word) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (bg : bits.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x bits v).1=flags f++full z++rest) (pos : 0<c.i.B)
    (witness : Word → PMF Bool) (hit : ∀ j,(entry c bits v z f j).1=true →
      SigmaQueueConditional.hit c.i (entry c bits v z f j).2=witness (entry c bits v z f j).2) :
    ((SigmaIndexedReplay.machine c r).run (encodeTuple [bits,full v])).map SigmaQueueConditional.unpack=
      loop (SigmaAdaptiveQueue.slot c.i) witness c.i.K (pending (SigmaIndexedConditional.initial c bits v z f)) := by
  rw [SigmaIndexedConditional.physical c r bits rest v z f rw bg vn out pos]
  let rows := List.ofFn (entry c bits v z f)
  let ws := SigmaSessionInitTape.selected rows
  have cap : ws.length≤c.i.B := (List.length_filterMap_le ..).trans (by simp [rows])
  have member (w) (hw : w∈ws) : ∃ j,(entry c bits v z f j).1=true ∧ (entry c bits v z f j).2=w := by
    obtain ⟨row,hr,eq⟩ := List.mem_filterMap.mp hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨j,by simpa [SigmaSessionInitTape.selected] using eq⟩
  have wide (w) (hw : w∈ws) : w.length=SigmaAdaptiveQueue.slot c.i := by
    obtain ⟨j,_,rfl⟩ := member w hw
    have size : (SigmaIndexedRows.row v z j).length=c.i.record := by simp [SigmaIndexedRows.row,SigmaOriginalRows.row,selector,rw]
    simp only [entry,SigmaAdaptiveHandoff.rowOf,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,List.length_append,
      Turing.MultiTapeTM.length_frame,List.length_nil,SigmaAdaptiveStop.rowWidth,size,bg,vn,SigmaAdaptiveQueue.slot]
    omega
  obtain ⟨⟨len,sz,_⟩,hold⟩ := SigmaSessionQueue.packed c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a ws cap wide
  apply SigmaPendingCoupling.couple _ _ _ _ _ ws hold
  · change _≤(SigmaSessionQueue.load c.i.B _ c.i.a ws).jobs.length
    rw [sz,Nat.mul_comm];exact Nat.mul_le_mul_right _ cap
  · exact len.symm ▸ cap
  · intro w hw
    obtain ⟨j,live,rfl⟩ := member w hw
    exact hit j live
end Foundations.SigmaIndexedWitnessLaw
