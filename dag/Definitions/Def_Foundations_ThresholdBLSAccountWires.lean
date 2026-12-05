import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdBLSExtractLaw

/-! Variable-width routes for the accountable terminal hash request and known-key correction. -/
namespace Foundations.ThresholdBLSAccountWires
open SigabaNeo Cslib GlueP Cascade.PacketRoute ShamirRoot Yao.PrepWriter

def messageW (B : ℕ) := field B 1
noncomputable def message (B : ℕ) := route B [1,2,3] (messageW B)
theorem message_run (B : ℕ) (m bits sig : Word) (h : (encodeTuple [m,bits,sig]).length≤B) :
    (message B).M.run (encodeTuple [m,bits,sig])=PMF.pure (m) := by
  rw [message,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_m := (field_len [m,bits,sig] m (by simp)).trans h
  have h_bits := (field_len [m,bits,sig] bits (by simp)).trans h
  have h_sig := (field_len [m,bits,sig] sig (by simp)).trans h
  simp (config:={decide:=true}) [messageW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_m,h_bits,h_sig]

def saveW (B : ℕ) := tuple [field B 2,tuple [tuple [field B 2,field B 1],lit []]]
noncomputable def save (B : ℕ) := route B [1,2] (saveW B)
theorem save_run (B : ℕ) (st raw : Word) (h : (encodeTuple [st,raw]).length≤B) :
    (save B).M.run (encodeTuple [st,raw])=PMF.pure (encodeTuple [raw,encodeTuple [encodeTuple [raw,st],[]]]) := by
  rw [save,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_st := (field_len [st,raw] st (by simp)).trans h
  have h_raw := (field_len [st,raw] raw (by simp)).trans h
  simp (config:={decide:=true}) [saveW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_st,h_raw]

def openSaveW (B : ℕ) := cat (field B 2) (tuple [field B 1])
noncomputable def openSave (B : ℕ) := route B [1,2] (openSaveW B)
theorem openSave_run (B : ℕ) (hsh sv : Word) (h : (encodeTuple [hsh,sv]).length≤B) :
    (openSave B).M.run (encodeTuple [hsh,sv])=PMF.pure (sv++encodeTuple [hsh]) := by
  rw [openSave,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_hsh := (field_len [hsh,sv] hsh (by simp)).trans h
  have h_sv := (field_len [hsh,sv] sv (by simp)).trans h
  simp (config:={decide:=true}) [openSaveW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_hsh,h_sv]

def openFieldsW (B : ℕ) := cat (field B 1) (cat (field B 2) (tuple [field B 3]))
noncomputable def openFields (B : ℕ) := route B [1,2,3] (openFieldsW B)
theorem openFields_run (B : ℕ) (raw st hsh : Word) (h : (encodeTuple [raw,st,hsh]).length≤B) :
    (openFields B).M.run (encodeTuple [raw,st,hsh])=PMF.pure (raw++(st++encodeTuple [hsh])) := by
  rw [openFields,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_raw := (field_len [raw,st,hsh] raw (by simp)).trans h
  have h_st := (field_len [raw,st,hsh] st (by simp)).trans h
  have h_hsh := (field_len [raw,st,hsh] hsh (by simp)).trans h
  simp (config:={decide:=true}) [openFieldsW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_raw,h_st,h_hsh]

def argsW (B : ℕ) := tuple [tuple [field B 5,field B 2,field B 7,field B 3],field B 1]
noncomputable def args (B : ℕ) := route B [1,2,3,4,5,6,7] (argsW B)
theorem args_run (B : ℕ) (m bits sig zero known view hsh : Word) (h : (encodeTuple [m,bits,sig,zero,known,view,hsh]).length≤B) :
    (args B).M.run (encodeTuple [m,bits,sig,zero,known,view,hsh])=PMF.pure (encodeTuple [encodeTuple [known,bits,hsh,sig],m]) := by
  rw [args,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_m := (field_len [m,bits,sig,zero,known,view,hsh] m (by simp)).trans h
  have h_bits := (field_len [m,bits,sig,zero,known,view,hsh] bits (by simp)).trans h
  have h_sig := (field_len [m,bits,sig,zero,known,view,hsh] sig (by simp)).trans h
  have h_zero := (field_len [m,bits,sig,zero,known,view,hsh] zero (by simp)).trans h
  have h_known := (field_len [m,bits,sig,zero,known,view,hsh] known (by simp)).trans h
  have h_view := (field_len [m,bits,sig,zero,known,view,hsh] view (by simp)).trans h
  have h_hsh := (field_len [m,bits,sig,zero,known,view,hsh] hsh (by simp)).trans h
  simp (config:={decide:=true}) [argsW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_m,h_bits,h_sig,h_zero,h_known,h_view,h_hsh]

def packW (B : ℕ) := tuple [field B 2,field B 1]
noncomputable def pack (B : ℕ) := route B [1,2] (packW B)
theorem pack_run (B : ℕ) (sig m : Word) (h : (encodeTuple [sig,m]).length≤B) :
    (pack B).M.run (encodeTuple [sig,m])=PMF.pure (encodeTuple [m,sig]) := by
  rw [pack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_sig := (field_len [sig,m] sig (by simp)).trans h
  have h_m := (field_len [sig,m] m (by simp)).trans h
  simp (config:={decide:=true}) [packW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_sig,h_m]

end Foundations.ThresholdBLSAccountWires
