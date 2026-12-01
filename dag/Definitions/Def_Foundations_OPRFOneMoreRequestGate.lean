import Definitions.Def_Foundations_OPRFOneMoreHashTransaction
import Definitions.Def_Foundations_BLSAggregateRowParse

/-! # Stateful decoding of second-hash requests in the one-more DH reduction
The first physical check recognizes exactly two canonical frames. A second
machine checks the group image on the selected field. Failure returns the
empty reply and restores the original serialized private state. -/
namespace Foundations.OPRFOneMoreRequestGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter BLSRecognition
open OPRFOneMoreTapeView
variable {G Y : Type}

def outerW (B : ℕ) := let f := field B
  tuple [f 1,tuple [lit [],f 2],cat (f 1) (framed (f 2))]
noncomputable def outer (B : ℕ) := route B [1,2] (outerW B)
theorem outer_run (B : ℕ) (w s : ROM.Word) (h : (encodeTuple [w,s]).length≤B) :
    (outer B).M.run (encodeTuple [w,s])=PMF.pure (encodeTuple [w,encodeTuple [[],s],w++MultiTapeTM.frame s]) := by
  rw [outer,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (v) (hv : v∈[w,s]) := (field_len _ _ hv).trans h
  simp (config:={decide:=true}) [outerW,value_tuple,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,cat,framed,lit,
    List.take_of_length_le (l w (by simp)),List.take_of_length_le (l s (by simp))]

def innerW (B : ℕ) := let f := field B
  tuple [f 2,tuple [lit [],f 3],tuple [f 1,f 2,f 3]]
noncomputable def inner (B : ℕ) := route B [1,2,3] (innerW B)
theorem inner_run (B : ℕ) (x v s : ROM.Word) (h : (encodeTuple [x,v,s]).length≤B) :
    (inner B).M.run (encodeTuple [x,v,s])=PMF.pure (encodeTuple [v,encodeTuple [[],s],encodeTuple [x,v,s]]) := by
  rw [inner,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[x,v,s]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [innerW,value_tuple,field,slice,env,Yao.PrepWriter.port,ld,updApp,Function.update_apply,lit,
    List.take_of_length_le (l x (by simp)),List.take_of_length_le (l v (by simp)),List.take_of_length_le (l s (by simp))]

noncomputable def emit (M : Machine) := SigmaParallel.stage M

noncomputable def stage (C : Codec G Y) (R : Message C.group) (B : ℕ) (M : Machine) :=
  chain (outer B) (fun b => BLSAdmission.stage (BLSPairFormat.recognizer B) b
    (chain (inner b) (fun c => BLSAdmission.stage R c (emit M))))

theorem image_iff (C : Codec G Y) (w : ROM.Word) : (∃ g,C.group g=w) ↔ (C.parse w).isSome := by
  constructor
  · rintro ⟨g,rfl⟩;simp [C.groupLaw]
  · cases h : C.parse w with
    | none => simp
    | some g => exact fun _ => ⟨g,C.canonical w g h⟩

noncomputable def effect (C : Codec G Y) (M : Machine) (w s : ROM.Word) : PMF ROM.Word :=
  match decode C 1 w with
  | some (.inr (.inl (x,g))) => M.run (encodeTuple [x,C.group g,s])
  | _ => PMF.pure (encodeTuple [[],s])

theorem law (C : Codec G Y) (R : Message C.group) (B : ℕ) (M : Machine) (w s : ROM.Word)
    (hi : (encodeTuple [w,s]).length≤B) :
    (stage C R B M).M.run (encodeTuple [w,s])=effect C M w s := by
  classical
  apply pure_chain _ _ _ _ (outer_run B w s hi)
  intro room
  rw [BLSAdmission.law _ _ _ _ _ _ room]
  have small := (field_len [w,s] w (by simp)).trans hi
  by_cases h : BLSPairFormat.Form B w
  · rw [if_pos h]
    obtain ⟨_,x,v,rfl⟩ := h
    have e : encodeTuple [x,v] ++ MultiTapeTM.frame s=encodeTuple [x,v,s] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    rw [e]
    have fit := (field_len _ _ (show encodeTuple [x,v]++MultiTapeTM.frame s ∈ [encodeTuple [x,v],encodeTuple [[],s],encodeTuple [x,v]++MultiTapeTM.frame s] by simp)).trans room
    rw [e] at fit
    apply pure_chain _ _ _ _ (inner_run _ x v s fit)
    intro cap
    rw [BLSAdmission.law _ _ _ _ _ _ cap]
    have d : decodeArgs 2 (encodeTuple [x,v])=some [x,v] := CPACipher.decodeArgs_encodeTuple [x,v]
    cases z : C.parse v with
    | none =>
      have invalid : ¬∃ g,C.group g=v := by simp [image_iff C,z]
      simp [effect,decode,d,z,invalid]
    | some g =>
      have eq := C.canonical v g z
      have ok : ∃ g,C.group g=v := ⟨g,eq⟩
      simp [effect,decode,d,z,ok,eq,emit,SigmaParallel.stage]
  · rw [if_neg h]
    have bad : decodeArgs 2 w=none := by
      cases d : decodeArgs 2 w with
      | none => rfl
      | some xs =>
        obtain ⟨len,eq⟩ := EtM.decodeArgs_some d
        rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp at len
        exact False.elim (h ⟨small,a,b,eq.symm⟩)
    simp [effect,decode,bad]

end Foundations.OPRFOneMoreRequestGate
