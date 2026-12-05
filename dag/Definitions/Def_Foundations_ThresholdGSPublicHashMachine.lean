import Definitions.Def_Foundations_ThresholdGSShareProofMachine
/-! # Public hash port sharing the GS proof simulator's persistent store -/
namespace Foundations.ThresholdGSPublicHashMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore

def prepW (B : ℕ) := let f := field B; tuple [tuple [f 2,f 3],f 4,cat (framed (f 2)) (f 5)]
noncomputable def prep (B : ℕ) := route B [1,2,3,4,5] (prepW B)
theorem prep_run (B : ℕ) (pw x tbl sl pl : ROM.Word) (h : (encodeTuple [pw,x,tbl,sl,pl]).length≤B) :
    (prep B).M.run (encodeTuple [pw,x,tbl,sl,pl])=PMF.pure (encodeTuple [encodeTuple [x,tbl],sl,MultiTapeTM.frame x ++ pl]) := by
  rw [prep,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (w) (hv : w∈[pw,x,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [prepW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l pw (by simp)),List.take_of_length_le (l x (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

def spreadW (B : ℕ) := let f := field B; cat (f 1) (tuple [f 2,f 3])
noncomputable def spread (B : ℕ) := route B [1,2,3] (spreadW B)
theorem spread_run (B : ℕ) (reply sl pl : ROM.Word) (h : (encodeTuple [reply,sl,pl]).length≤B) :
    (spread B).M.run (encodeTuple [reply,sl,pl])=PMF.pure (reply ++ encodeTuple [sl,pl]) := by
  rw [spread,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (w) (hv : w∈[reply,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [spreadW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l reply (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

def packW (B : ℕ) := let f := field B; tuple [f 1,tuple [f 2,f 3,f 4]]
noncomputable def pack (B : ℕ) := route B [1,2,3,4] (packW B)
theorem pack_run (B : ℕ) (v tbl sl pl : ROM.Word) (h : (encodeTuple [v,tbl,sl,pl]).length≤B) :
    (pack B).M.run (encodeTuple [v,tbl,sl,pl])=PMF.pure (encodeTuple [v,encodeTuple [tbl,sl,pl]]) := by
  rw [pack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (w) (hv : w∈[v,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [packW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l v (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

noncomputable def finish (B : ℕ) := chain (spread B) pack

theorem finish_run (B : ℕ) (v tbl sl pl : ROM.Word) (h : (encodeTuple [encodeTuple [v,tbl],sl,pl]).length≤B) :
    (finish B).M.run (encodeTuple [encodeTuple [v,tbl],sl,pl]) = PMF.pure (encodeTuple [v,encodeTuple [tbl,sl,pl]]) := by
  apply pure_chain _ _ _ _ (spread_run _ _ _ _ h)
  intro fit
  have eq : encodeTuple [v,tbl] ++ encodeTuple [sl,pl]=encodeTuple [v,tbl,sl,pl] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at fit ⊢
  exact pack_run _ _ _ _ _ fit

noncomputable def stage (B m n ell : ℕ) := chain (ThresholdGSShareProofRoutes.request B) (fun b =>
  carry (prep b) (fun _ => SigmaParallel.stage (FSCacheTape.machine m n ell)) finish)

theorem run (h : ROM.Params) (B m n : ℕ) (pw x : ROM.Word) (s : ROM.State)
    (valid : x.length≤h.maxInput) (hm : s.table.length≤m) (hl : h.outLen≤n)
    (hx : x.length≤n) (ht : (tableWord s.table).length≤n) (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    (stage B m n h.outLen).M.run (encodeTuple [pw,stateWord s,x]) =
      (ROM.hash h true x s).map packed := by
  apply pure_chain _ _ _ _ (ThresholdGSShareProofRoutes.request_run _ _ _ _ hi)
  intro fit
  rw [← PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (prep_run _ pw x (tableWord s.table) (encodeTuple s.schemeLog) (encodeTuple s.publicLog) fit)
    _ _ (fun _ => FSCacheTape.hash_law h true m n s x valid hm hl hx ht)
  intro r hr input
  have rr : r.2.schemeLog=s.schemeLog ∧ r.2.publicLog=x::s.publicLog := by
    cases e : s.table.lookup x with
    | none =>
      rw [hash_fresh h true x s valid e] at hr
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨rfl,rfl⟩
    | some v =>
      rw [hash_hit h true x v s valid e] at hr
      rw [(PMF.mem_support_pure_iff ..).mp hr]
      exact ⟨rfl,rfl⟩
  simpa only [Function.comp_apply,packed,stateWord,rr.1,rr.2,encodeTuple_cons] using
    finish_run _ r.1 (tableWord r.2.table) (encodeTuple s.schemeLog) (MultiTapeTM.frame x ++ encodeTuple s.publicLog) input

theorem portLaw (h : ROM.Params) (B m n : ℕ) (pw x : ROM.Word) (s : ROM.State)
    (valid : x.length≤h.maxInput) (hm : s.table.length≤m) (hl : h.outLen≤n)
    (hx : x.length≤n) (ht : (tableWord s.table).length≤n) (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    ROMProofQueryGame.Simulator.step (stage B m n h.outLen).M pw x (stateWord s) =
      (ROM.hash h true x s).map (fun r => (r.1,stateWord r.2)) := by
  have physical := run h B m n pw x s valid hm hl hx ht hi
  unfold ROMProofQueryGame.Simulator.step
  rw [physical,PMF.map_comp]
  apply congrArg (fun f => PMF.map f _)
  funext r
  simp only [Function.comp_apply,packed]
  rw [show decodeArgs 2 (encodeTuple [r.1,stateWord r.2])=_ from CPACipher.decodeArgs_encodeTuple [r.1,stateWord r.2]]

end Foundations.ThresholdGSPublicHashMachine
