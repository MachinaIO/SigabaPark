import Definitions.Def_Foundations_SigmaParsedReplayCost

/-! The source need only output its nomination bits and responses. Copy the
original challenges from the verifier tape into the corresponding saved rows. -/
namespace Foundations.SigmaOriginalRows
open SigabaNeo Cslib RSAHashWires RSAHashStages IDNamedFork SigmaReplayTapeLayout ShamirRoot
open SigmaAdaptiveSchedule (Config saved)
open SigmaAdaptiveOnline (flags records)
open SigmaAdaptiveTranspose (catAll catEval)
def width (c : Config) (r : ℕ) := c.i.B+c.i.B*r
def each (c : Config) (r j : ℕ) : Expr := .cat (.take c.h (.drop (j*c.h) (.reg 2)))
    (.take r (.drop (j*r) (.drop c.i.B (.reg 0))))
def joined (c : Config) (r : ℕ) := catAll (List.ofFn fun j : Fin c.i.B => each c r j.val)
def order (c : Config) (r : ℕ) := tuple [.reg 1,.reg 2,.take c.i.B (.reg 0),joined c r]
noncomputable def rearrange (c : Config) (r : ℕ) := route [width c r,c.i.g,c.i.n] (order c r)
def row {B h r : ℕ} (v : Fin B → C h) (z : Fin B → C r) (j : Fin B) := List.ofFn (Fin.append (v j) (z j))
theorem parse (c : Config) (r : ℕ) (b : List Bool) (v : Fin c.i.B → C c.h) (z : Fin c.i.B → C r)
    (f : Fin c.i.B → Bool) (recWidth : c.i.record=c.h+r) (cg : b.length=c.i.g) (vn : c.i.B*c.h=c.i.n) :
    let ws := [flags f++full z,b,full v]
    (rearrange c r).M.run (encodeTuple ws)=PMF.pure (encodeTuple (saved b (full v) (flags f) (records c (row v z)))) := by
  intro ws
  have fv : (flags f).length=c.i.B := by simp [flags,SigmaReplayTapeLayout.width]
  have shape : ws.map List.length=[width c r,c.i.g,c.i.n] := by simp [ws,width,fv,SigmaReplayTapeLayout.width,cg,vn]
  let E := eval id (encodeTuple ws) ws
  have cell (j : Fin c.i.B) : E (each c r j.val)=row v z j := by
    simp only [E,each,eval,ws,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,←fv,List.drop_left]
    rw [SigmaBookBitmap.chunk v j,SigmaBookBitmap.chunk z j,row,List.ofFn_fin_append]
  have rows : E (joined c r)=records c (row v z) := by
    rw [show E (joined c r)=(List.ofFn fun j : Fin c.i.B => each c r j.val).flatMap E from catEval ..]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,cell,records,full,blocks]
    congr 1
    apply congrArg List.ofFn
    funext j
    apply List.ext_getElem
    · simp [row,recWidth]
    · intro k ha hb
      simp [SigmaAdaptiveBatchInput.recBits,List.getElem?_eq_getElem ha]
  apply (route_run _ (order c r) ws shape).trans
  apply congrArg PMF.pure
  simp only [order,eval_tuple,List.map_cons,List.map_nil]
  change encodeTuple [b,full v,((flags f)++full z).take c.i.B,E (joined c r)]=_
  have take : ((flags f)++full z).take c.i.B=flags f := (congrArg (fun n => ((flags f)++full z).take n) fv.symm).trans List.take_left
  rw [take,rows];rfl
end Foundations.SigmaOriginalRows
