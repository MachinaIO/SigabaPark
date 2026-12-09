import Definitions.Def_Foundations_SigmaIndexedRows

namespace Foundations.SigmaIndexedReplay
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout ShamirRoot RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaIndexedRows (row rearrange)
def parser (c : Config) (r : ℕ) := {c with i:={c.i with record:=r}}
noncomputable def machine (c : Config) (r : ℕ) :=
  (SigmaParsedReplay.keep (parser c r)).M.andThenLin ((rearrange c r).M.andThenLin (SigmaAdaptiveOnline.machine c))
theorem run (c : Config) (r : ℕ) (coins rest : List Bool) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (rw : c.i.record=c.i.B+(c.h+r)) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++full z++rest) (pos : 0<c.i.B) :
    let xs := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x coins v j (f j) (row v z j)
    (machine c r).run (encodeTuple [coins,full v])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaAdaptiveQueue.kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  let d := parser c r
  let data := flags f++full z
  have dw : data.length=SigmaParsedReplay.payload d := by simp [data,flags,d,parser,SigmaParsedReplay.payload,SigmaReplayTapeLayout.width]
  have rd : (SigmaParsedReplay.read d).run (encodeTuple [coins,full v])=PMF.pure data := by
    rw [SigmaParsedReplay.read,SigmaReplayFixedWidth.run]
    change (((SigmaBookBitmap.logMachine c.A c.x c.i.g c.i.B c.h).run _).map _)=_
    rw [SigmaBookBitmap.recorded _ _ _ cg v,PMF.pure_map]
    apply congrArg PMF.pure
    simp only [Inline.pairOut,out,List.append_assoc,←dw,data]
    simpa only [data,List.append_assoc] using SigmaBookBitmap.firstBits data (rest++_)
  have sw : [coins,full v].map List.length=SigmaParsedReplay.wsizes d := by simp [SigmaParsedReplay.wsizes,d,parser,cg,SigmaReplayTapeLayout.width,vn]
  have k := save_run (SigmaParsedReplay.wsizes d) (.input) (SigmaParallel.stage (SigmaParsedReplay.read d)) [coins,full v] data sw (by exact rd)
  change (SigmaParsedReplay.keep (parser c r)).M.run (encodeTuple [coins,full v])=_ at k
  rw [machine,Machine.run_andThenLin,k,PMF.pure_bind,Machine.run_andThenLin,SigmaIndexedRows.parse c r coins v z f rw cg vn,PMF.pure_bind]
  exact SigmaAdaptiveOnline.run c coins v f (row v z) cg vn (fun j => by simp [row,SigmaOriginalRows.row,selector,rw]) pos
end Foundations.SigmaIndexedReplay
