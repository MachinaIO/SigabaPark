import Definitions.Def_Foundations_SigmaAdaptiveNominatedCost

/-! Boneh–Shoup, Theorem 19.24. Read the nomination bits followed by one
fixed-width response slot per session from the original prover output. Feed
both blocks directly to the stopping-position sweep on the same two tapes. -/
namespace Foundations.SigmaParsedReplay
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout ShamirRoot RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
def payload (c : Config) := c.i.B+c.i.B*c.i.record
noncomputable def read (c : Config) := SigmaReplayFixedWidth.backend (payload c)
  (SigmaBookBitmap.logMachine c.A c.x c.i.g c.i.B c.h)
def wsizes (c : Config) := [c.i.g,c.i.n]
noncomputable def keep (c : Config) := save (wsizes c) .input (SigmaParallel.stage (read c))
def order (c : Config) := tuple [.reg 1,.reg 2,.take c.i.B (.reg 0),.drop c.i.B (.reg 0)]
noncomputable def splitFields (c : Config) := route (payload c::wsizes c) (order c)
noncomputable def machine (c : Config) := (keep c).M.andThenLin ((splitFields c).M.andThenLin (SigmaAdaptiveOnline.machine c))
theorem run (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (rest : List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++records c r++rest)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0<c.i.B) :
    let xs := List.ofFn fun j => SigmaAdaptiveHandoff.rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple [coins,full v])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaAdaptiveQueue.kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (SigmaAdaptiveQueue.slot c.i) c.i.a (SigmaSessionInitTape.selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  let data := flags f++records c r
  have fv : (flags f).length=c.i.B := by simp [flags,SigmaReplayTapeLayout.width]
  have rv : (records c r).length=c.i.B*c.i.record := SigmaReplayTapeLayout.width _
  have dw : data.length=payload c := by simp [data,payload,fv,rv]
  let ws := [coins,full v]
  have sw : ws.map List.length=wsizes c := by simp [ws,wsizes,cg,SigmaReplayTapeLayout.width,vn]
  have rd : (read c).run (encodeTuple ws)=PMF.pure data := by
    rw [read,SigmaReplayFixedWidth.run,SigmaBookBitmap.recorded _ _ _ cg v,PMF.pure_map]
    simp only [Inline.pairOut,out,List.append_assoc,←dw,data]
    apply congrArg PMF.pure
    simpa only [data,List.append_assoc] using SigmaBookBitmap.firstBits data (rest++_)
  have k := save_run (wsizes c) (.input) (SigmaParallel.stage (read c)) ws data sw (by exact rd)
  change (keep c).M.run (encodeTuple [coins,full v])=_ at k
  have sf : (data::ws).map List.length=payload c::wsizes c := by simp only [List.map_cons,dw,sw]
  have rt := route_run _ (order c) (data::ws) sf
  have sp : (splitFields c).M.run (encodeTuple (data::ws))=PMF.pure (encodeTuple (saved coins (full v) (flags f) (records c r))) := by
    apply rt.trans
    apply congrArg PMF.pure
    simp [ws,order,saved,eval_tuple,eval,data,←fv]
  rw [machine,Machine.run_andThenLin,k,PMF.pure_bind,Machine.run_andThenLin,sp,PMF.pure_bind]
  exact SigmaAdaptiveOnline.run c coins v f r cg vn sz pos
end Foundations.SigmaParsedReplay
