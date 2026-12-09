import Definitions.Def_Foundations_ThresholdGSPublicHashMachine
/-! Scheme hash requests update the dealer log while preserving the public log and shared cache. -/
namespace Foundations.ThresholdVESSPrivateHash
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore

def prepW (B : ℕ) := let f := field B; tuple [tuple [f 2,f 3],cat (framed (f 2)) (f 4),f 5]
noncomputable def prep (B : ℕ) := route B [1,2,3,4,5] (prepW B)
theorem prep_run (B : ℕ) (pw x tbl sl pl : ROM.Word) (h : (encodeTuple [pw,x,tbl,sl,pl]).length≤B) :
    (prep B).M.run (encodeTuple [pw,x,tbl,sl,pl])=PMF.pure (encodeTuple [encodeTuple [x,tbl],MultiTapeTM.frame x ++ sl,pl]) := by
  rw [prep,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (w) (hv : w∈[pw,x,tbl,sl,pl]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [prepW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l pw (by simp)),List.take_of_length_le (l x (by simp)),List.take_of_length_le (l tbl (by simp)),List.take_of_length_le (l sl (by simp)),List.take_of_length_le (l pl (by simp))]

noncomputable def stage (B m n ell : ℕ) := chain (ThresholdGSShareProofRoutes.request B) (fun b =>
  carry (prep b) (fun _ => SigmaParallel.stage (FSCacheTape.machine m n ell)) ThresholdGSPublicHashMachine.finish)

theorem run (h : ROM.Params) (B m n : ℕ) (pw x : ROM.Word) (s : ROM.State)
    (valid : x.length≤h.maxInput) (hm : s.table.length≤m) (hl : h.outLen≤n)
    (hx : x.length≤n) (ht : (tableWord s.table).length≤n) (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    (stage B m n h.outLen).M.run (encodeTuple [pw,stateWord s,x]) =
      (ROM.hash h false x s).map packed := by
  apply pure_chain _ _ _ _ (ThresholdGSShareProofRoutes.request_run _ _ _ _ hi)
  intro fit
  rw [← PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (prep_run _ pw x (tableWord s.table) (encodeTuple s.schemeLog) (encodeTuple s.publicLog) fit)
    _ _ (fun _ => FSCacheTape.hash_law h false m n s x valid hm hl hx ht)
  intro r hr input
  have rr : r.2.schemeLog=x::s.schemeLog ∧ r.2.publicLog=s.publicLog := by
    cases e : s.table.lookup x with
    | none =>
      rw [hash_fresh h false x s valid e] at hr
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨rfl,rfl⟩
    | some v =>
      rw [hash_hit h false x v s valid e] at hr
      rw [(PMF.mem_support_pure_iff ..).mp hr]
      exact ⟨rfl,rfl⟩
  simpa only [Function.comp_apply,packed,stateWord,rr.1,rr.2,encodeTuple_cons] using
    ThresholdGSPublicHashMachine.finish_run _ r.1 (tableWord r.2.table) (MultiTapeTM.frame x ++ encodeTuple s.schemeLog) (encodeTuple s.publicLog) input

end Foundations.ThresholdVESSPrivateHash
