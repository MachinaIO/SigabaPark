import Definitions.Def_Foundations_FiatShamirROMProgramming
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_FSCacheTape

/-! Shared GS simulator store. Each proof writes one tagged entry in the lookup
format consumed by the physical public hash tape. -/
namespace Foundations.ThresholdGSProofStore
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ROM
open Yao.PrepWriter Cascade.PacketRoute FiatShamirROMProgramming

abbrev tableWord := FSCacheTape.wire
def stateWord (s : ROM.State) := encodeTuple [tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]
def packed (r : ROM.Word × ROM.State) := encodeTuple [r.1,stateWord r.2]
def fields (label t z c : ROM.Word) (s : ROM.State) := [label,t,z,c,tableWord s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]

def writer (N : ℕ) :=
  let f := field N
  let addr := tuple [f 1,f 2]
  let tbl := cat (framed (tuple [addr,lit [false],f 4])) (f 5)
  let log := cat (framed addr) (f 6)
  tuple [tuple [f 2,f 3],tuple [tbl,log,f 7]]

noncomputable def stage (N : ℕ) := route N [1,2,3,4,5,6,7] (writer N)

theorem run (N : ℕ) (label t z c : ROM.Word) (s : ROM.State)
    (h : (encodeTuple (fields label t z c s)).length≤N) :
    (stage N).M.run (encodeTuple (fields label t z c s))=PMF.pure (packed (result s label (t,z) c)) := by
  have fit (v : ROM.Word) (hv : v∈fields label t z c s) := (field_len _ _ hv).trans h
  have a := fit label (by simp [fields]); have b := fit t (by simp [fields])
  have d := fit z (by simp [fields]); have e := fit c (by simp [fields])
  have f := fit (tableWord s.table) (by simp [fields])
  have j := fit (encodeTuple s.schemeLog) (by simp [fields])
  have k := fit (encodeTuple s.publicLog) (by simp [fields])
  change (FSCacheTape.wire s.table).length ≤ N at f
  simp only [FSCacheTape.wire, FSCacheTape.tagged, List.map_map] at f
  rw [stage,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp [writer,value_tuple,field,slice,cat,framed,env,port,ld,updApp,fields,
    List.take_of_length_le,a,b,d,e,f,j,k,packed,result,stateWord,tableWord,FSCacheTape.wire,FSCacheTape.tagged,GGM.encE,lit,program,record,coordinate,encodeTuple_cons]

theorem cost (N : ℕ) : (stage N).M.cost ≤ KM*(10000*(N+1))^2 := by
  apply (stage N).cost.trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [stage,route,writer,field,slice,cat,framed,tuple,lit];omega

end Foundations.ThresholdGSProofStore
