import Definitions.Def_Foundations_BLSAggregateSetup
/-! # Read one raw aggregate row and validate its key and message -/
namespace Foundations.BLSAggregateRowParse
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSRecognition BLSAggregateROM
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSAggregateSetup (view state)
abbrev W := List Bool

def plainW (B : ℕ) := tuple [field B 1,lit [],field B 2]
noncomputable def plain (B : ℕ) := route B [1,2] (plainW B)
theorem plain_run (B : ℕ) (k m : W) (h : (encodeTuple [k,m]).length≤B) :
    (plain B).M.run (encodeTuple [k,m]) = PMF.pure (encodeTuple [k,[],m]) := by
  rw [plain,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,m]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hm := len m (by simp)
  simp (config:={decide:=true}) [plainW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hm]

theorem plain_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => plain b) := by
  intro b hb
  simp only [plain,plainW,route,tuple,Yao.PrepWriter.framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def framedW (B : ℕ) := tuple [field B 1,lit [],cat (field B 1) (tuple [field B 2])]
noncomputable def framed (B : ℕ) := route B [1,2] (framedW B)
theorem framed_run (B : ℕ) (w m : W) (h : (encodeTuple [w,m]).length≤B) :
    (framed B).M.run (encodeTuple [w,m]) = PMF.pure (encodeTuple [w,[],w++encodeTuple [m]]) := by
  rw [framed,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[w,m]) := (field_len _ x hx).trans h
  have hw := len w (by simp)
  have hm := len m (by simp)
  simp (config:={decide:=true}) [framedW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hw,List.take_of_length_le hm]

theorem framed_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => framed b) := by
  intro b hb
  simp only [framed,framedW,route,tuple,Yao.PrepWriter.framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def keyGateW (B : ℕ) := tuple [field B 1,lit [],tuple [field B 1,field B 2,field B 3]]
noncomputable def keyGate (B : ℕ) := route B [1,2,3] (keyGateW B)
theorem keyGate_run (B : ℕ) (k proof m : W) (h : (encodeTuple [k,proof,m]).length≤B) :
    (keyGate B).M.run (encodeTuple [k,proof,m]) = PMF.pure (encodeTuple [k,[],encodeTuple [k,proof,m]]) := by
  rw [keyGate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,proof,m]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hm := len m (by simp)
  simp (config:={decide:=true}) [keyGateW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hm]

theorem keyGate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => keyGate b) := by
  intro b hb
  simp only [keyGate,keyGateW,route,tuple,Yao.PrepWriter.framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def msgGateW (B : ℕ) := tuple [field B 3,lit [],tuple [field B 1,field B 2,field B 3]]
noncomputable def msgGate (B : ℕ) := route B [1,2,3] (msgGateW B)
theorem msgGate_run (B : ℕ) (k proof m : W) (h : (encodeTuple [k,proof,m]).length≤B) :
    (msgGate B).M.run (encodeTuple [k,proof,m]) = PMF.pure (encodeTuple [m,[],encodeTuple [k,proof,m]]) := by
  rw [msgGate,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,proof,m]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hm := len m (by simp)
  simp (config:={decide:=true}) [msgGateW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hm]

theorem msgGate_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => msgGate b) := by
  intro b hb
  simp only [msgGate,msgGateW,route,tuple,Yao.PrepWriter.framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

def keepW (B : ℕ) := tuple [field B 1,field B 2,field B 3]
noncomputable def keep (B : ℕ) := route B [1,2,3] (keepW B)
theorem keep_run (B : ℕ) (k proof m : W) (h : (encodeTuple [k,proof,m]).length≤B) :
    (keep B).M.run (encodeTuple [k,proof,m]) = PMF.pure (encodeTuple [k,proof,m]) := by
  rw [keep,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[k,proof,m]) := (field_len _ x hx).trans h
  have hk := len k (by simp)
  have hproof := len proof (by simp)
  have hm := len m (by simp)
  simp (config:={decide:=true}) [keepW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hk,List.take_of_length_le hproof,List.take_of_length_le hm]

theorem keep_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => keep b) := by
  intro b hb
  simp only [keep,keepW,route,tuple,Yao.PrepWriter.framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

variable {I : Type} (P : Certified.Params) (code : I ↪ ROM.Word) (K : Subgroup P) (R : Message code)

noncomputable def messages (B : ℕ) :=
  chain (msgGate B) fun C => BLSAdmission.stage R C (keep C)
noncomputable def checks (B : ℕ) :=
  chain (keyGate B) fun C => BLSAdmission.stage K C (messages code R C)
noncomputable def machine (pop : Bool) (B : ℕ) :=
  if pop then chain (framed B) fun C => BLSAdmission.stage (BLSPairFormat.recognizer B) C (checks P code K R C)
  else chain (plain B) (checks P code K R)

open Classical in
theorem checks_run (k proof m : W) (B : ℕ) (h : (encodeTuple [k,proof,m]).length≤B) :
    (checks P code K R B).M.run (encodeTuple [k,proof,m]) = PMF.pure
      (if k∈keys P ∧ ∃ i,code i=m then encodeTuple [k,proof,m] else []) := by
  classical
  apply pure_chain _ _ _ _ (keyGate_run _ _ _ _ h)
  intro h₁
  rw [BLSAdmission.law _ _ _ _ _ _ h₁]
  by_cases hk : k∈keys P
  · rw [if_pos hk]
    apply pure_chain _ _ _ _ (msgGate_run _ _ _ _ ((field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₁))
    intro h₂
    rw [BLSAdmission.law _ _ _ _ _ _ h₂]
    by_cases hm : ∃ i,code i=m
    · simpa only [hk,hm,true_and,ite_true] using keep_run _ k proof m
        ((field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₂)
    · simp [hm]
  · simp [hk]

noncomputable def output (pop : Bool) (w m : W) : W :=
  ((BLSAggregateOutput.unpackKey P pop w).bind (fun a =>
    (decodeBy code m).map (fun i => encodeTuple [a.1.val,a.2,code i]))).getD []

open Classical in
theorem key_output (pop : Bool) (k proof m : W) :
    output P code pop (view pop k proof) m =
      (if k∈keys P ∧ ∃ i,code i=m then encodeTuple [k,if pop then proof else [],m] else []) := by
  classical
  by_cases hk : k∈keys P <;> by_cases hm : ∃ i,code i=m <;> cases pop <;>
    simp [output,view,BLSAggregateOutput.unpackKey,readKey,EtM.decodeArgs_pair,decodeBy,hk,hm]
  all_goals rw [Classical.choose_spec hm]

theorem run (pop : Bool) (w m : W) (B : ℕ) (h : (encodeTuple [w,m]).length≤B) :
    (machine P code K R pop B).M.run (encodeTuple [w,m]) = PMF.pure (output P code pop w m) := by
  classical
  cases pop
  · unfold machine
    simp only [Bool.false_eq_true,ite_false]
    apply pure_chain _ _ _ _ (plain_run _ _ _ h)
    intro h₁
    exact (checks_run P code K R w [] m _ h₁).trans
      (congrArg PMF.pure (key_output P code false w [] m).symm)
  · unfold machine
    simp only [ite_true]
    apply pure_chain _ _ _ _ (framed_run _ _ _ h)
    intro h₁
    rw [BLSAdmission.law _ _ _ _ _ _ h₁]
    by_cases hw : BLSPairFormat.Form B w
    · rw [if_pos hw]
      obtain ⟨_,k,proof,rfl⟩ := hw
      have hf := (field_len _ _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans h₁
      rw [BLSQuotaMachine.append_tuple] at hf ⊢
      exact (checks_run P code K R k proof m _ hf).trans
        (congrArg PMF.pure (key_output P code true k proof m).symm)
    · rw [if_neg hw]
      have bad : decodeArgs 2 w=none := by
        cases hz : decodeArgs 2 w with
        | none => rfl
        | some xs =>
          obtain ⟨len,eq⟩ := EtM.decodeArgs_some hz
          rcases xs with _|⟨k,_|⟨p,_|⟨x,xs⟩⟩⟩ <;> simp at len
          exact False.elim (hw ⟨(field_len _ w List.mem_cons_self).trans h,k,p,eq.symm⟩)
      simp [output,BLSAggregateOutput.unpackKey,bad]

end Foundations.BLSAggregateRowParse
