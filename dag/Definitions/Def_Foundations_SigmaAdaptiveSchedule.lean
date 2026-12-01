import Definitions.Def_Foundations_SigmaAdaptiveProbeMark
import Definitions.Def_Foundations_SigmaAdaptiveBatchInput
import Definitions.Def_Foundations_RevocationTreeBatch

namespace Foundations.SigmaAdaptiveSchedule
open SigabaNeo SigabaNeo.Tape Cslib IDNamedFork SigmaReplayTapeLayout ShamirRoot
open Yao.PrepWriter Cascade.PacketRoute
abbrev Word := List Bool
structure Config where
  i : SigmaAdaptiveQueue.Config
  A : Machine 1
  x : Word
  h : ℕ
def limits (c : Config) : IDCompiledCost.Arg := ⟨c.A,2*(c.i.g+c.x.length)+2,c.i.B,c.h⟩
def sizes (c : Config) := [c.i.g,c.i.n,c.i.B,c.i.B*c.i.record]
def col (c : Config) (k : ℕ) : Writer :=
  tuple [tuple [slice 1 0 k,lit c.x],tuple (List.ofFn fun j : Fin c.i.B => slice 2 (j.val*c.h) c.h),lit []]
def wire (c : Config) (N : ℕ) : Writer :=
  tuple ((List.range (c.i.g+1)).map (col c)++[field N 1,field N 2,field N 3,field N 4])
def cap (c : Config) := RSAHashStages.bytes (sizes c)
noncomputable def stage (c : Config) := route (cap c) [1,2,3,4] (wire c (cap c))
def saved (b v flags records : Word) := [b,v,flags,records]
theorem colVal (c : Config) (b : Word) (v : Fin c.i.B → C c.h) (flags records : Word) (k : ℕ) :
    let ws := saved b (full v) flags records
    (col c k).value (env (GlueP.ld [1,2,3,4] ws))=SigmaAdaptiveProbeMark.raw (limits c) c.x b v k := by
  intro ws
  have block (j : Fin c.i.B) : ((full v).drop (j.val*c.h)).take c.h=List.ofFn (v j) := SigmaBookBitmap.chunk v j
  simp [col,value_tuple,slice,lit,ws,saved,env,port,GlueP.ld,GlueP.updApp,List.map_ofFn,Function.comp_def,block,
    SigmaAdaptiveProbeMark.raw,IDBankRouting.enc,IDChallengeBankTape.answers,IDChallengeBankTape.history,IDPairLoader.outer,
    Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  exact congrArg (fun l : List Word => Turing.MultiTapeTM.frame (encodeTuple l)) (List.map_ofFn (f:=v) (g:=fun a : C c.h => List.ofFn a)).symm
theorem run (c : Config) (coins : Word) (v : Fin c.i.B → C c.h) (flags records : Word)
    (sz : (saved coins (full v) flags records).map List.length=sizes c) :
    let ws := saved coins (full v) flags records
    (stage c).M.run (encodeTuple ws)=PMF.pure (encodeTuple
      ((List.range (c.i.g+1)).map (SigmaAdaptiveProbeMark.raw (limits c) c.x coins v)++ws)) := by
  intro ws
  have capw : (encodeTuple ws).length≤cap c := by rw [RSAHashStages.enc_len,sz];rfl
  have clean (w : Word) (hw : w∈ws) := List.take_of_length_le ((field_len ws w hw).trans capw)
  have b := clean coins (by simp [ws,saved])
  have a := clean (full v) (by simp [ws,saved])
  have d := clean flags (by simp [ws,saved])
  have r := clean records (by simp [ws,saved])
  rw [stage,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl capw]
  apply congrArg PMF.pure
  have cc (k : ℕ) : (col c k).value (env (GlueP.ld [1,2,3,4] ws))=SigmaAdaptiveProbeMark.raw (limits c) c.x coins v k := colVal c coins v flags records k
  simp only [wire,value_tuple,List.map_append,List.map_map,Function.comp_def,cc,List.map_cons,List.map_nil]
  simp [ws,saved,field,slice,env,port,GlueP.ld,GlueP.updApp,b,a,d,r]
end Foundations.SigmaAdaptiveSchedule
