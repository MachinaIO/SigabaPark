import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdBLSPadMask

/-! Reorder variable-width extraction fields for uniform cap-sized scalar and signer padding. -/
namespace Foundations.ThresholdBLSExtractRoutes
open SigabaNeo Cslib GlueP Cascade.PacketRoute ShamirRoot Yao.PrepWriter

def firstW (B : ℕ) := tuple [field B 1,field B 2,field B 3,field B 4]
noncomputable def first (B : ℕ) := route B [1,2,3,4] (firstW B)
theorem first_run (B : ℕ) (known bits hash sig : Word) (h : (encodeTuple [known,bits,hash,sig]).length≤B) :
    (first B).M.run (encodeTuple [known,bits,hash,sig])=PMF.pure (encodeTuple [known,bits,hash,sig]) := by
  rw [first,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_known := (field_len [known,bits,hash,sig] known (by simp)).trans h
  have h_bits := (field_len [known,bits,hash,sig] bits (by simp)).trans h
  have h_hash := (field_len [known,bits,hash,sig] hash (by simp)).trans h
  have h_sig := (field_len [known,bits,hash,sig] sig (by simp)).trans h
  simp (config:={decide:=true}) [firstW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_known,h_bits,h_hash,h_sig]

def secondW (B : ℕ) := tuple [field B 2,field B 1,field B 3,field B 4]
noncomputable def second (B : ℕ) := route B [1,2,3,4] (secondW B)
theorem second_run (B : ℕ) (known bits hash sig : Word) (h : (encodeTuple [known,bits,hash,sig]).length≤B) :
    (second B).M.run (encodeTuple [known,bits,hash,sig])=PMF.pure (encodeTuple [bits,known,hash,sig]) := by
  rw [second,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_known := (field_len [known,bits,hash,sig] known (by simp)).trans h
  have h_bits := (field_len [known,bits,hash,sig] bits (by simp)).trans h
  have h_hash := (field_len [known,bits,hash,sig] hash (by simp)).trans h
  have h_sig := (field_len [known,bits,hash,sig] sig (by simp)).trans h
  simp (config:={decide:=true}) [secondW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_known,h_bits,h_hash,h_sig]

def readyW (B : ℕ) := tuple [field B 2,field B 1,field B 3,field B 4]
noncomputable def ready (B : ℕ) := route B [1,2,3,4] (readyW B)
theorem ready_run (B : ℕ) (bits known hash sig : Word) (h : (encodeTuple [bits,known,hash,sig]).length≤B) :
    (ready B).M.run (encodeTuple [bits,known,hash,sig])=PMF.pure (encodeTuple [known,bits,hash,sig]) := by
  rw [ready,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_bits := (field_len [bits,known,hash,sig] bits (by simp)).trans h
  have h_known := (field_len [bits,known,hash,sig] known (by simp)).trans h
  have h_hash := (field_len [bits,known,hash,sig] hash (by simp)).trans h
  have h_sig := (field_len [bits,known,hash,sig] sig (by simp)).trans h
  simp (config:={decide:=true}) [readyW,value_tuple,field,slice,env,port,cat,lit,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_bits,h_known,h_hash,h_sig]

end Foundations.ThresholdBLSExtractRoutes
