import Definitions.Def_Foundations_SigmaOriginalRows

/-! Prefix each saved row with the session's one-hot identity. This remains
available to the backend after random suffix sampling has erased the split position. -/
namespace Foundations.SigmaIndexedRows
open SigabaNeo Cslib RSAHashWires RSAHashStages IDNamedFork SigmaReplayTapeLayout ShamirRoot
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaAdaptiveTranspose (catAll catEval)
open SigmaOriginalRows (width)
def entry (c : Config) (r : ℕ) (j : Fin c.i.B) : Expr :=
  .cat (.literal (selector j)) (SigmaOriginalRows.each c r j)
def joined (c : Config) (r : ℕ) := catAll (List.ofFn fun j : Fin c.i.B => entry c r j)
def order (c : Config) (r : ℕ) := tuple [.reg 1,.reg 2,.take c.i.B (.reg 0),joined c r]
noncomputable def rearrange (c : Config) (r : ℕ) := route [width c r,c.i.g,c.i.n] (order c r)
def row {B h r : ℕ} (v : Fin B → C h) (z : Fin B → C r) (j : Fin B) := selector j ++ SigmaOriginalRows.row v z j
theorem parse (c : Config) (r : ℕ) (b : List Bool) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (recWidth : c.i.record=c.i.B+(c.h+r)) (cg : b.length=c.i.g) (vn : c.i.B*c.h=c.i.n) :
    let ws := [flags f++full z,b,full v]
    (rearrange c r).M.run (encodeTuple ws)=PMF.pure (encodeTuple (saved b (full v) (flags f) (records c (row v z)))) := by
  intro ws
  have fv : (flags f).length=c.i.B := by simp [flags,SigmaReplayTapeLayout.width]
  have shape : ws.map List.length=[width c r,c.i.g,c.i.n] := by simp [ws,SigmaOriginalRows.width,fv,SigmaReplayTapeLayout.width,cg,vn]
  let E := eval id (encodeTuple ws) ws
  have cell (j : Fin c.i.B) : E (entry c r j)=row v z j := by
    simp only [E,entry,SigmaOriginalRows.each,eval,ws,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,←fv,List.drop_left]
    rw [SigmaBookBitmap.chunk v j,SigmaBookBitmap.chunk z j,row,SigmaOriginalRows.row,List.ofFn_fin_append,List.map_id]
  have rows : E (joined c r)=records c (row v z) := by
    rw [show E (joined c r)=(List.ofFn fun j : Fin c.i.B => entry c r j).flatMap E from catEval ..]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,cell,records,full,blocks]
    congr 1
    apply congrArg List.ofFn
    funext j
    apply List.ext_getElem
    · simp [row,selector,SigmaOriginalRows.row,recWidth]
    · intro k ha hb
      simp [SigmaAdaptiveBatchInput.recBits,List.getElem?_eq_getElem ha]
  apply (route_run _ (order c r) ws shape).trans
  apply congrArg PMF.pure
  simp only [order,eval_tuple,List.map_cons,List.map_nil]
  change encodeTuple [b,full v,((flags f)++full z).take c.i.B,E (joined c r)]=_
  have take : ((flags f)++full z).take c.i.B=flags f := (congrArg (fun n => ((flags f)++full z).take n) fv.symm).trans List.take_left
  rw [take,rows];rfl
end Foundations.SigmaIndexedRows
