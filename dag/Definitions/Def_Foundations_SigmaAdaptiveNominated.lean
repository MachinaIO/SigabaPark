import Definitions.Def_Foundations_SigmaAdaptiveOnlineCost

namespace Foundations.SigmaAdaptiveNominated
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout RSAHashStages RSAHashWires ShamirRoot
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaAdaptiveQueue (slot kernel)
open SigmaAdaptiveHandoff (rowOf)
open SigmaSessionInitTape (selected)
def widths (c : Config) := [c.i.g,c.i.n,c.i.B*c.i.record]
def tapes := tuple [.reg 0,.reg 1]
noncomputable def recorder (c : Config) := SigmaBookBitmap.bitmap c.A c.x c.i.g c.i.B c.h
noncomputable def record (c : Config) := save (widths c) tapes (SigmaParallel.stage (recorder c))
def order := tuple [.reg 1,.reg 2,.reg 0,.reg 3]
noncomputable def routeFlags (c : Config) := route (c.i.B::widths c) order
noncomputable def machine (c : Config) := (record c).M.andThenLin ((routeFlags c).M.andThenLin (SigmaAdaptiveOnline.machine c))
theorem run (c : Config) (coins : List Bool) (v : Fin c.i.B → C c.h) (f : Fin c.i.B → Bool)
    (r : Fin c.i.B → List Bool) (rest : List Bool) (cg : coins.length=c.i.g) (vn : c.i.B*c.h=c.i.n)
    (out : (evaluate c.A c.x coins v).1=flags f++rest)
    (sz : ∀ j,(r j).length=c.i.record) (pos : 0 < c.i.B) :
    let xs := List.ofFn fun j => rowOf c.i c.A c.x coins v j (f j) (r j)
    (machine c).run (encodeTuple [coins,full v,records c r])=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot c.i) c.i.a (kernel c.i)) c.i.K
        (SigmaSessionQueue.load c.i.B (slot c.i) c.i.a (selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  let ws := [coins,full v,records c r]
  have fv : (flags f).length=c.i.B := by simp only [flags,SigmaReplayTapeLayout.width,Nat.mul_one]
  have rv : (records c r).length=c.i.B*c.i.record := SigmaReplayTapeLayout.width _
  have sizes : ws.map List.length=widths c := by simp [ws,widths,cg,SigmaReplayTapeLayout.width,vn,rv]
  have nom := SigmaBookBitmap.nomination c.A c.x coins (flags f) rest cg v out fv
  have first : (record c).M.run (encodeTuple ws)=PMF.pure (encodeTuple (flags f::ws)) :=
    save_run _ _ _ _ _ sizes (by simpa [tapes,eval_tuple,eval,ws,recorder,SigmaParallel.stage] using nom)
  have ws2 : (flags f::ws).map List.length=c.i.B::widths c := by simp only [List.map_cons,fv,sizes]
  have after : (routeFlags c).M.run (encodeTuple (flags f::ws))=PMF.pure (encodeTuple (saved coins (full v) (flags f) (records c r))) :=
    (route_run _ order _ ws2).trans (by rfl)
  rw [machine,Machine.run_andThenLin,first,PMF.pure_bind,Machine.run_andThenLin,after,PMF.pure_bind]
  exact SigmaAdaptiveOnline.run c coins v f r cg vn sz pos
end Foundations.SigmaAdaptiveNominated
