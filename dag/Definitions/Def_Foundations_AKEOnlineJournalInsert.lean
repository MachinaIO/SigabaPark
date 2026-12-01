import Definitions.Def_Foundations_AKEOnlineJournalLookup
import Definitions.Def_Foundations_AKEOnlineTicketSigner

/-! Prefix both new issued tickets to the serialized public journal in the
same order as private issuance, keeping the prior journal bytes verbatim. -/
namespace Foundations.AKEOnlineJournalInsert
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEOnlinePublicJournal AKEOnlineJournalLookup
open Cascade Cascade.PacketRoute Cascade.RedLookup Yao.PrepWriter

def ports : List (Fin 42) := [1,2,3,4,5,6,7,8,9,10,11,12]
def entry (B : ℕ) (other peer cipher tag : Fin 40) := tuple [
  tuple [field B other,field B peer,field B 3,field B 4,field B cipher,field B tag],
  lit [false],field B 11]
def writer (B : ℕ) :=
  cat (framed (entry B 6 1 7 8)) (cat (framed (entry B 5 2 9 10)) (field B 12))
noncomputable def stage (B : ℕ) := route B ports (writer B)
def bytes (b : PublicBook) := tableWord (tagged (rows b))
def input (b : PublicBook) (p q rp rq left right : W) (z : W × Ticket × Ticket) :=
  encodeTuple [p,q,rp,rq,left,right,z.2.1.cipher,z.2.1.tag,z.2.2.cipher,z.2.2.tag,z.1,bytes b]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem run (B : ℕ) (b : PublicBook) (p q rp rq left right : W) (z : W × Ticket × Ticket)
    (fit : (input b p q rp rq left right z).length ≤ B) :
    (stage B).M.run (input b p q rp rq left right z) =
      PMF.pure (bytes (AKEOnlinePublicJournal.log b p q rp rq left right z)) := by
  obtain ⟨k,⟨c,t⟩,⟨d,u⟩⟩ := z
  let ws := [p,q,rp,rq,left,right,c,t,d,u,k,bytes b]
  have h (w : W) (hw : w ∈ ws) := List.take_of_length_le ((field_len ws w hw).trans fit)
  change (route B ports (writer B)).M.run (encodeTuple ws) = _
  rw [route_run _ _ _ _ (by unfold ports GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  have hf (w : W) (hw : w ∈ ws) : w.take B=w := h w hw
  simp (config:={decide:=true}) only [writer,cat,framed,entry,value_tuple,List.map_cons,List.map_nil]
  simp (config:={decide:=true}) [bytes,tableWord,tagged,rows,AKEOnlinePublicJournal.log,fields,publicIndex,
    GGM.encE,field,slice,lit,env,port,GlueP.ld,GlueP.updApp,ports,ws,
    hf p (by simp [ws]),hf q (by simp [ws]),hf rp (by simp [ws]),hf rq (by simp [ws]),
    hf left (by simp [ws]),hf right (by simp [ws]),hf c (by simp [ws]),hf t (by simp [ws]),
    hf d (by simp [ws]),hf u (by simp [ws]),hf k (by simp [ws])]

  have rest := hf (bytes b) (by simp [ws])
  simp [bytes,tableWord,tagged,rows,fields] at rest
  rw [List.take_of_length_le rest]
  rfl

theorem cost_poly : ∃ C e : ℕ, ∀ B : ℕ, (stage B).M.cost ≤ C*(B+1)^e := by
  have h : MerkleBounds.Poly id (fun B => (stage B).bound) := by
    have hB : MerkleBounds.Poly id (fun i : ℕ => i) := MerkleBounds.linear (by intro; simp)
    simp only [stage,route,ports,writer,entry,tuple,framed,cat,lit,field,slice,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  obtain ⟨C,e,h⟩ := h
  exact ⟨C,e,fun B => (stage B).cost.trans (h B)⟩

end Foundations.AKEOnlineJournalInsert
