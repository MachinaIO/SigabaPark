import Definitions.Def_Foundations_FSCacheTape
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! A closed tape hash port on the tagged shared proof/hash cache. It carries
both logs, handles oversized queries, and permits duplicate programmed keys. -/
namespace Foundations.FSLoggedHashPort
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot

def packet (x : ROM.Word) (s : ROM.State) :=
  encodeTuple [x,FSCacheTape.wire s.table,encodeTuple s.schemeLog,encodeTuple s.publicLog]
def tail (b : Bool) (h : ROM.Params) (x : ROM.Word) (s : ROM.State) :=
  [x.drop h.maxInput,FSCacheTape.wire s.table,encodeTuple (record b s x).schemeLog,encodeTuple (record b s x).publicLog]
def layout (b : Bool) (L N : ℕ) :=
  let f := field N
  let log := fun j => cat (framed (f 1)) (f j)
  tuple [tuple [f 1,f 2],slice 1 L N,f 2,if b then f 3 else log 3,if b then log 4 else f 4]
noncomputable def prep (b : Bool) (L N : ℕ) := route N [1,2,3,4] (layout b L N)
def finishExpr (N : ℕ) :=
  let f := field N
  blank 2 (cat (f 1) (tuple [f 4,f 5])) (tuple [lit [],f 3,f 4,f 5])
noncomputable def finish (N : ℕ) := route N [1,2,3,4,5] (finishExpr N)
def bytes (N : ℕ) := 32*(N+1)
noncomputable def cache (h : ROM.Params) (m N : ℕ) : Stage :=
  ⟨FSCacheTape.machine m N h.outLen,_,FSCacheTape.cost ..⟩
noncomputable def mid (h : ROM.Params) (m N : ℕ) := first (bytes N) (cache h m N)
noncomputable def machine (b : Bool) (h : ROM.Params) (m N : ℕ) :=
  ShamirRoot.seq (prep b h.maxInput N) (ShamirRoot.seq (mid h m N) (finish (mid h m N).bound))

theorem pre (b : Bool) (h : ROM.Params) (N : ℕ) (x : ROM.Word) (s : ROM.State)
    (fit : (packet x s).length≤N) : (prep b h.maxInput N).M.run (packet x s)=
      PMF.pure (encodeTuple (encodeTuple [x,FSCacheTape.wire s.table]::tail b h x s)) := by
  have a : x.length≤N ∧ (FSCacheTape.wire s.table).length≤N ∧ (encodeTuple s.schemeLog).length≤N ∧
      (encodeTuple s.publicLog).length≤N := by simp [packet,GGM.length_encodeTuple'] at fit ⊢;omega
  rw [packet,prep,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  cases b <;> simp [layout,value_tuple,cat,framed,slice,field,env,port,ld,updApp,tail,record,
    List.take_of_length_le,a.1,a.2.1,a.2.2.1,a.2.2.2,encodeTuple_cons,List.length_drop,
    show x.length-h.maxInput≤N by omega]

theorem post (N : ℕ) (w flag tab sl pl : ROM.Word) (fit : (encodeTuple [w,flag,tab,sl,pl]).length≤N) :
    (finish N).M.run (encodeTuple [w,flag,tab,sl,pl])=PMF.pure
    (if flag=[] then w++encodeTuple [sl,pl] else encodeTuple [[],tab,sl,pl]) := by
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  simp [GGM.length_encodeTuple'] at fit
  simp [finishExpr,blank,value_tuple,cat,slice,field,lit,env,port,ld,updApp,List.take_of_length_le,
    show w.length≤N by omega,show tab.length≤N by omega,show sl.length≤N by omega,show pl.length≤N by omega]

theorem apply_hash (b : Bool) (h : ROM.Params) (m N : ℕ) (x : ROM.Word) (s : ROM.State)
    (fit : (packet x s).length≤N) (entries : s.table.length≤m) (width : h.outLen≤N) :
    (machine b h m N).M.run (packet x s)=(ROM.hash h b x s).map (fun r => packet r.1 r.2) := by
  let T := FSCacheTape.wire s.table
  let t := tail b h x s
  let inw := encodeTuple [x,T]
  have size : (encodeTuple (inw::t)).length≤bytes N := by
    cases b <;> simp [inw,t,tail,T,record,packet,bytes,GGM.length_encodeTuple',List.length_drop] at fit ⊢ <;> omega
  let M := mid h m N
  have stageLaw := first_run (bytes N) (cache h m N) inw t size
  change M.M.run _ = _ at stageLaw
  rw [machine,followed _ _ _ _ (pre b h N x s fit),ShamirRoot.seq,Machine.run_andThenLin,stageLaw,PMF.bind_map]
  let output (w : ROM.Word) := if x.drop h.maxInput=[] then w++encodeTuple [(t[2]!), (t[3]!)] else
    encodeTuple [[],T,(t[2]!),(t[3]!)]
  have next (w) (hw : w∈((cache h m N).M.run inw).support) :
      (finish M.bound).M.run (encodeTuple (w::t))=PMF.pure (output w) := by
    have mem : encodeTuple (w::t) ∈ (M.M.run (encodeTuple (inw::t))).support := by
      rw [stageLaw]; exact (PMF.mem_support_map_iff ..).mpr ⟨w,hw,rfl⟩
    have cap := (MLoop.length_le_time_of_mem_run _ _ _ mem).trans (le_trans (by unfold Machine.cost;omega) M.cost)
    exact post _ _ _ _ _ _ cap
  have dist : ((cache h m N).M.run inw).bind (fun w => (finish M.bound).M.run (encodeTuple (w::t))) =
      ((cache h m N).M.run inw).map output := by
    rw [←PMF.bind_pure_comp]; exact Probability.PMF.bind_congr_on_support _ _ _ next
  change ((cache h m N).M.run inw).bind (fun w => (finish M.bound).M.run (encodeTuple (w::t)))=_
  rw [dist]
  by_cases valid : x.length≤h.maxInput
  · have a : x.length≤N ∧ T.length≤N := by simp [packet,GGM.length_encodeTuple'] at fit;dsimp [T];omega
    rw [show (cache h m N).M.run inw=_ from FSCacheTape.hash_law h b m N s x valid entries width a.1 a.2,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    have eq : r.2.schemeLog=(record b s x).schemeLog ∧ r.2.publicLog=(record b s x).publicLog := by
      cases ht : s.table.lookup x with
      | none =>
        rw [hash_fresh _ _ _ _ valid ht] at hr
        obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        exact ⟨rfl,rfl⟩
      | some v =>
        rw [hash_hit _ _ _ _ _ valid ht,PMF.mem_support_pure_iff] at hr
        subst r;exact ⟨rfl,rfl⟩
    simp [output,t,tail,packet,eq.1,eq.2,valid,encodeTuple_nil,encodeTuple_cons,List.append_assoc,Function.comp_def]
  · have ne : x.drop h.maxInput≠[] := by intro eq;have := congrArg List.length eq;simp at this;omega
    cases b <;> simp [output,ne,t,tail,ROM.hash,valid,packet,T,record] <;> exact PMF.map_const ..

open ElGamalM
def cacheBudget (h : ROM.Params) (m N : ℕ) :=
  Carry.onFirstFactor (bytes N)*(KM*(400*(m+1)*(FSCacheTape.bound N+1)+3*h.outLen)^2)
def hashBudget (h : ROM.Params) (m N : ℕ) :=
  let B := cacheBudget h m N
  500000*(KM*(10000*(h.maxInput+N+1))^2)*(500000*B*(KM*(10000*(B+1))^2))
theorem price (b : Bool) (h : ROM.Params) (m N : ℕ) :
    (machine b h m N).M.cost≤hashBudget h m N := by
  have pr : (prep b h.maxInput N).bound≤KM*(10000*(h.maxInput+N+1))^2 := by
    cases b <;> simp [prep,route,layout,tuple,field,cat,framed,slice,lit] <;> gcongr <;> omega
  have endBound (B : ℕ) : (finish B).bound≤KM*(10000*(B+1))^2 := by
    simp [finish,route,finishExpr,blank,tuple,field,cat,framed,slice,lit];gcongr <;> omega
  apply (machine b h m N).cost.trans
  unfold machine ShamirRoot.seq hashBudget
  change 500000*(prep b h.maxInput N).bound*(500000*cacheBudget h m N*(finish (cacheBudget h m N)).bound)≤_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ pr) (Nat.mul_le_mul_left _ (endBound _))

end Foundations.FSLoggedHashPort
