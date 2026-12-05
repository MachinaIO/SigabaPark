import Definitions.Def_Foundations_FSProgrammedOutputTape
import Definitions.Def_Foundations_FiatShamirROMComputational

/-! Install a canonical one-conversation transcript into the serialized shared
ROM. The public and scheme query logs remain observable. -/
namespace Foundations.FSConversationInstall
open SigabaNeo SigabaNeo.Tape.Prog GlueP GGMHM ROM FSProgrammedOutputTape
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
def tail (y : ROM.Word) (s : ROM.State) := [y,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]
def flat (N : ℕ) := cat (field N 1) (tuple [field N 2,field N 3,field N 4,field N 5])
def reorder (N : ℕ) := tuple [field N 4,field N 1,field N 3,field N 2,field N 5,field N 6,field N 7]
noncomputable def unpack (N : ℕ) := route N [1,2,3,4,5] (flat N)
noncomputable def arrange (N : ℕ) := route N [1,2,3,4,5,6,7] (reorder N)
noncomputable def machine (N : ℕ) := seq (unpack N) (seq (arrange N) (stage N))

theorem run (N : ℕ) (y t c z : ROM.Word) (s : ROM.State)
    (h : (encodeTuple (encodeTuple [t,c,z]::tail y s)).length≤N) :
    (machine N).M.run (encodeTuple (encodeTuple [t,c,z]::tail y s)) =
      PMF.pure (packed (FiatShamirROMProgramming.result s y (t,z) c)) := by
  let ts := encodeTuple [t,c,z]
  let ws := ts::tail y s
  have fit (w : ROM.Word) (hw : w∈ws) := (field_len ws _ hw).trans h
  have a := fit ts (by simp [ws])
  have b := fit y (by simp [ws,tail])
  have d := fit (tableWord s.table) (by simp [ws,tail])
  have e := fit (encodeTuple s.schemeLog) (by simp [ws,tail])
  have f := fit (encodeTuple s.publicLog) (by simp [ws,tail])
  have hflat : (unpack N).M.run (encodeTuple ws)=PMF.pure (encodeTuple ([t,c,z]++tail y s)) := by
    rw [unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
    simp only [ts,encodeTuple_cons,encodeTuple_nil,List.append_nil] at a
    simp [flat,ws,tail,value_tuple,cat,field,slice,env,port,ld,updApp,
      List.take_of_length_le,a,b,d,e,f,ts,encodeTuple_cons,encodeTuple_nil,List.append_assoc] at *
    rw [List.take_of_length_le (by simpa using a)]
    simp [List.append_assoc]
  let mid := [t,c,z]++tail y s
  have hm : (encodeTuple mid).length≤N := by
    simp [ws,ts,mid,tail,GGM.length_encodeTuple'] at h ⊢;omega
  have lim (w : ROM.Word) (hw : w∈mid) := (field_len mid _ hw).trans hm
  have ht := lim t (by simp [mid]);have hc := lim c (by simp [mid]);have hz := lim z (by simp [mid])
  have order : (arrange N).M.run (encodeTuple mid)=PMF.pure (encodeTuple (fields y t z c s)) := by
    rw [arrange,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hm]
    simp [reorder,value_tuple,mid,tail,fields,field,slice,env,port,ld,updApp,
      List.take_of_length_le,ht,hc,hz,b,d,e,f]
  rw [machine,followed _ _ _ _ hflat,followed _ _ _ _ order]
  apply FSProgrammedOutputTape.run
  simp [fields,mid,tail,GGM.length_encodeTuple'] at hm ⊢;omega

theorem cost (N : ℕ) : (machine N).M.cost ≤ 500000^2 * (KM*(10000*(N+1))^2)^3 := by
  have a : (unpack N).bound ≤ KM*(10000*(N+1))^2 := by
    simp [unpack,route,flat,field,slice,cat,tuple,lit,framed];gcongr <;> omega
  have b : (arrange N).bound ≤ KM*(10000*(N+1))^2 := by
    simp [arrange,route,reorder,field,slice,tuple,lit,cat,framed];gcongr <;> omega
  have c : (stage N).bound ≤ KM*(10000*(N+1))^2 := by
    simp [stage,route,writer,field,slice,cat,framed,tuple,lit];gcongr <;> omega
  apply (machine N).cost.trans
  change 500000*(unpack N).bound*(500000*(arrange N).bound*(stage N).bound)≤_
  calc
    _ ≤ 500000*(KM*(10000*(N+1))^2)*(500000*(KM*(10000*(N+1))^2)*(KM*(10000*(N+1))^2)) := by gcongr
    _ = _ := by ring

end Foundations.FSConversationInstall
