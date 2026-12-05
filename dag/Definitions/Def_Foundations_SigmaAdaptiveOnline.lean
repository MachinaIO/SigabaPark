import Definitions.Def_Foundations_SigmaAdaptiveSweep

namespace Foundations.SigmaAdaptiveOnline
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout
open SigmaAdaptiveSchedule (Config saved sizes)
open SigmaAdaptiveBatchInput (cols packet recBits)
open SigmaAdaptiveQueue (slot kernel)
open SigmaAdaptiveHandoff (rowOf)
open SigmaSessionInitTape (selected)
def budget (c : Config) := RSAHashStages.bytes [c.i.g,c.i.n,c.i.B*(c.i.g+1),c.i.B,c.i.B*c.i.record]
def flags {B : ℕ} (f : Fin B → Bool) := full (fun j (_ : Fin 1) => f j)
def records (c : Config) (r : Fin c.i.B → List Bool) := full (recBits r c.i.record)
noncomputable def machine (c : Config) := SigmaAdaptiveSweep.machine c (budget c)
theorem run (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0 < c.i.B) :
    let xs := List.ofFn fun j => rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple (saved coins (full v) (flags f) (records c r)))=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot c.i) c.i.a (kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (slot c.i) c.i.a (selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  have fv : (flags f).length=c.i.B := by simp only [flags,width,Nat.mul_one]
  have rv : (records c r).length=c.i.B*c.i.record := width _
  have shape : (saved coins (full v) (flags f) (records c r)).map List.length=sizes c :=
    by simp only [saved,sizes,List.map_cons,List.map_nil,cg,width,vn,fv,rv]
  have fit : (encodeTuple (SigmaAdaptiveBatchLaw.fields (packet c.i c.A c.x coins v f r))).length≤budget c := by
    rw [RSAHashStages.enc_len]
    simp only [SigmaAdaptiveBatchLaw.fields,packet,List.map_cons,List.map_nil,cg,width,vn,Nat.mul_one,budget]
    rfl
  exact (SigmaAdaptiveSweep.sweep c (budget c) coins v (flags f) (records c r) cg shape).trans
    (SigmaAdaptiveBatchInput.run c.i (budget c) c.A c.x coins v f r cg vn sz fit pos)
end Foundations.SigmaAdaptiveOnline
