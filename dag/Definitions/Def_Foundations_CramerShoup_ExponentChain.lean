import Definitions.Def_Foundations_CramerShoup_Calculate

/-! # Decryption subgroup tests, shared secret and verification tag

Nine saved-state instructions evaluate the two subgroup tests, the shared
secret, and the hash-dependent tag. The digest is used as a binary exponent.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable (C : CramerShoup.Comp)

def ins_vq : Instruction := ⟨.inr (C.P.elt 0), .inl 1, .inr (ex C C.P.q)⟩
def ins_wq : Instruction := ⟨.inr (C.P.elt 0), .inl 3, .inr (ex C C.P.q)⟩
def ins_v0 : Instruction := ⟨.inr (C.P.elt 0), .inl 3, .inl 5⟩
def ins_z (_ : CramerShoup.Comp) : Instruction := ⟨.inl 0, .inl 5, .inl 7⟩
def ins_v1 : Instruction := ⟨.inr (C.P.elt 0), .inl 5, .inl 9⟩
def ins_h1 (_ : CramerShoup.Comp) : Instruction := ⟨.inl 0, .inl 7, .inl 11⟩
def ins_v2 : Instruction := ⟨.inr (C.P.elt 0), .inl 7, .inl 13⟩
def ins_h2 (_ : CramerShoup.Comp) : Instruction := ⟨.inl 0, .inl 9, .inl 15⟩
def ins_tag (_ : CramerShoup.Comp) : Instruction := ⟨.inl 2, .inl 0, .inl 8⟩

noncomputable def chain_tag := (Instruction.machine C (ins_tag C))
theorem bounded_chain_tag : Bounded (fun C _ => chain_tag C) := by
  apply Instruction.bounded ins_tag
  intro C; simp [ins_tag,Instruction.light,Select.opWeight]
theorem det_chain_tag : (chain_tag C).Deterministic :=
  Instruction.deterministic C _

noncomputable def chain_h2 := (Instruction.machine C (ins_h2 C)).andThenLin (chain_tag C)
theorem bounded_chain_h2 : Bounded (fun C _ => chain_h2 C) := by
  apply Bounded.seq _ bounded_chain_tag
  apply Instruction.bounded ins_h2
  intro C; simp [ins_h2,Instruction.light,Select.opWeight]
theorem det_chain_h2 : (chain_h2 C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_tag C)

noncomputable def chain_v2 := (Instruction.machine C (ins_v2 C)).andThenLin (chain_h2 C)
theorem bounded_chain_v2 : Bounded (fun C _ => chain_v2 C) := by
  apply Bounded.seq _ bounded_chain_h2
  apply Instruction.bounded ins_v2
  intro C; simp [ins_v2,Instruction.light,Select.opWeight]
theorem det_chain_v2 : (chain_v2 C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_h2 C)

noncomputable def chain_h1 := (Instruction.machine C (ins_h1 C)).andThenLin (chain_v2 C)
theorem bounded_chain_h1 : Bounded (fun C _ => chain_h1 C) := by
  apply Bounded.seq _ bounded_chain_v2
  apply Instruction.bounded ins_h1
  intro C; simp [ins_h1,Instruction.light,Select.opWeight]
theorem det_chain_h1 : (chain_h1 C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_v2 C)

noncomputable def chain_v1 := (Instruction.machine C (ins_v1 C)).andThenLin (chain_h1 C)
theorem bounded_chain_v1 : Bounded (fun C _ => chain_v1 C) := by
  apply Bounded.seq _ bounded_chain_h1
  apply Instruction.bounded ins_v1
  intro C; simp [ins_v1,Instruction.light,Select.opWeight]
theorem det_chain_v1 : (chain_v1 C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_h1 C)

noncomputable def chain_z := (Instruction.machine C (ins_z C)).andThenLin (chain_v1 C)
theorem bounded_chain_z : Bounded (fun C _ => chain_z C) := by
  apply Bounded.seq _ bounded_chain_v1
  apply Instruction.bounded ins_z
  intro C; simp [ins_z,Instruction.light,Select.opWeight]
theorem det_chain_z : (chain_z C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_v1 C)

noncomputable def chain_v0 := (Instruction.machine C (ins_v0 C)).andThenLin (chain_z C)
theorem bounded_chain_v0 : Bounded (fun C _ => chain_v0 C) := by
  apply Bounded.seq _ bounded_chain_z
  apply Instruction.bounded ins_v0
  intro C; simp [ins_v0,Instruction.light,Select.opWeight]
theorem det_chain_v0 : (chain_v0 C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_z C)

noncomputable def chain_wq := (Instruction.machine C (ins_wq C)).andThenLin (chain_v0 C)
theorem bounded_chain_wq : Bounded (fun C _ => chain_wq C) := by
  apply Bounded.seq _ bounded_chain_v0
  apply Instruction.bounded ins_wq
  intro C; simp [ins_wq,Instruction.light,Select.opWeight]
theorem det_chain_wq : (chain_wq C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_v0 C)

noncomputable def chain_vq := (Instruction.machine C (ins_vq C)).andThenLin (chain_wq C)
theorem bounded_chain_vq : Bounded (fun C _ => chain_vq C) := by
  apply Bounded.seq _ bounded_chain_wq
  apply Instruction.bounded ins_vq
  intro C; simp [ins_vq,Instruction.light,Select.opWeight]
theorem det_chain_vq : (chain_vq C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Instruction.deterministic C _) (det_chain_wq C)

theorem run_chain (hv : C.P.Valid) (dig v w a b a1 b1 a2 b2 c ct : List Bool)
    (rv : residue C v) (rw0 : residue C w) (hs : Fits C [dig,v,w,a,b,a1,b1,a2,b2,c,ct]) :
    let vq := powerWord C (C.P.elt 0) v (ex C C.P.q)
    let wq := powerWord C (C.P.elt 0) w (ex C C.P.q)
    let v0 := powerWord C (C.P.elt 0) v a
    let z := powerWord C v0 w b
    let v1 := powerWord C (C.P.elt 0) v a1
    let h1 := powerWord C v1 w b1
    let v2 := powerWord C (C.P.elt 0) v a2
    let h2 := powerWord C v2 w b2
    let tag := powerWord C h1 h2 dig
    (chain_vq C).run (encodeTuple [dig,v,w,a,b,a1,b1,a2,b2,c,ct]) = PMF.pure (encodeTuple [tag,h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := by
  intro vq wq v0 z v1 h1 v2 h2 tag
  have h0 := residue_elt C hv 0
  have heq : (ex C C.P.q).length ≤ 16*Sz C := by simp [ex,length_toBits,W,DHM.DHImpl.W]; have := width_le_Sz C; omega
  have ok_vq : (ins_vq C).Valid C [dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (C.P.elt 0).length < Nb C; rw [length_elt]; have := width_le_Sz C; unfold Nb; omega
    · simp [ins_vq,Select.Good]
    · change (ex C C.P.q).length < Nb C; have := width_le_Sz C; unfold Nb; omega
    · exact h0
    · exact rv
    · exact heq
  have step_vq := Instruction.run_machine C (ins_vq C) hv [dig,v,w,a,b,a1,b1,a2,b2,c,ct] hs (by simp) ok_vq
  have fits_vq : Fits C (vq::[dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_vq C) hs
  change _ = PMF.pure (encodeTuple (vq::[dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_vq
  have ok_wq : (ins_wq C).Valid C [vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (C.P.elt 0).length < Nb C; rw [length_elt]; have := width_le_Sz C; unfold Nb; omega
    · simp [ins_wq,Select.Good]
    · change (ex C C.P.q).length < Nb C; have := width_le_Sz C; unfold Nb; omega
    · exact h0
    · exact rw0
    · exact heq
  have step_wq := Instruction.run_machine C (ins_wq C) hv [vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_vq (by simp) ok_wq
  have fits_wq : Fits C (wq::[vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_wq C) fits_vq
  change _ = PMF.pure (encodeTuple (wq::[vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_wq
  have ok_v0 : (ins_v0 C).Valid C [wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (C.P.elt 0).length < Nb C; rw [length_elt]; have := width_le_Sz C; unfold Nb; omega
    · simp [ins_v0,Select.Good]
    · simp [ins_v0,Select.Good]
    · exact h0
    · exact rv
    · exact hs a (by simp)
  have step_v0 := Instruction.run_machine C (ins_v0 C) hv [wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_wq (by simp) ok_v0
  have fits_v0 : Fits C (v0::[wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_v0 C) fits_wq
  have r_v0 : residue C v0 := residue_power C hv _ _ _
  change _ = PMF.pure (encodeTuple (v0::[wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_v0
  have ok_z : (ins_z C).Valid C [v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [ins_z,Select.Good]
    · simp [ins_z,Select.Good]
    · simp [ins_z,Select.Good]
    · exact r_v0
    · exact rw0
    · exact hs b (by simp)
  have step_z := Instruction.run_machine C (ins_z C) hv [v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_v0 (by simp) ok_z
  have fits_z : Fits C (z::[v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_z C) fits_v0
  change _ = PMF.pure (encodeTuple (z::[v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_z
  have ok_v1 : (ins_v1 C).Valid C [z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (C.P.elt 0).length < Nb C; rw [length_elt]; have := width_le_Sz C; unfold Nb; omega
    · simp [ins_v1,Select.Good]
    · simp [ins_v1,Select.Good]
    · exact h0
    · exact rv
    · exact hs a1 (by simp)
  have step_v1 := Instruction.run_machine C (ins_v1 C) hv [z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_z (by simp) ok_v1
  have fits_v1 : Fits C (v1::[z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_v1 C) fits_z
  have r_v1 : residue C v1 := residue_power C hv _ _ _
  change _ = PMF.pure (encodeTuple (v1::[z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_v1
  have ok_h1 : (ins_h1 C).Valid C [v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [ins_h1,Select.Good]
    · simp [ins_h1,Select.Good]
    · simp [ins_h1,Select.Good]
    · exact r_v1
    · exact rw0
    · exact hs b1 (by simp)
  have step_h1 := Instruction.run_machine C (ins_h1 C) hv [v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_v1 (by simp) ok_h1
  have fits_h1 : Fits C (h1::[v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_h1 C) fits_v1
  have r_h1 : residue C h1 := residue_power C hv _ _ _
  change _ = PMF.pure (encodeTuple (h1::[v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_h1
  have ok_v2 : (ins_v2 C).Valid C [h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (C.P.elt 0).length < Nb C; rw [length_elt]; have := width_le_Sz C; unfold Nb; omega
    · simp [ins_v2,Select.Good]
    · simp [ins_v2,Select.Good]
    · exact h0
    · exact rv
    · exact hs a2 (by simp)
  have step_v2 := Instruction.run_machine C (ins_v2 C) hv [h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_h1 (by simp) ok_v2
  have fits_v2 : Fits C (v2::[h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_v2 C) fits_h1
  have r_v2 : residue C v2 := residue_power C hv _ _ _
  change _ = PMF.pure (encodeTuple (v2::[h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_v2
  have ok_h2 : (ins_h2 C).Valid C [v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [ins_h2,Select.Good]
    · simp [ins_h2,Select.Good]
    · simp [ins_h2,Select.Good]
    · exact r_v2
    · exact rw0
    · exact hs b2 (by simp)
  have step_h2 := Instruction.run_machine C (ins_h2 C) hv [v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_v2 (by simp) ok_h2
  have fits_h2 : Fits C (h2::[v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct]) := Instruction.fits C (ins_h2 C) fits_v2
  have r_h2 : residue C h2 := residue_power C hv _ _ _
  change _ = PMF.pure (encodeTuple (h2::[v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_h2
  have ok_tag : (ins_tag C).Valid C [h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [ins_tag,Select.Good]
    · simp [ins_tag,Select.Good]
    · simp [ins_tag,Select.Good]
    · exact r_h1
    · exact r_h2
    · exact hs dig (by simp)
  have step_tag := Instruction.run_machine C (ins_tag C) hv [h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct] fits_h2 (by simp) ok_tag
  change _ = PMF.pure (encodeTuple (tag::[h2,v2,h1,v1,z,v0,wq,vq,dig,v,w,a,b,a1,b1,a2,b2,c,ct])) at step_tag
  rw [chain_vq,Machine.run_andThenLin,step_vq,PMF.pure_bind]
  rw [chain_wq,Machine.run_andThenLin,step_wq,PMF.pure_bind]
  rw [chain_v0,Machine.run_andThenLin,step_v0,PMF.pure_bind]
  rw [chain_z,Machine.run_andThenLin,step_z,PMF.pure_bind]
  rw [chain_v1,Machine.run_andThenLin,step_v1,PMF.pure_bind]
  rw [chain_h1,Machine.run_andThenLin,step_h1,PMF.pure_bind]
  rw [chain_v2,Machine.run_andThenLin,step_v2,PMF.pure_bind]
  rw [chain_h2,Machine.run_andThenLin,step_h2,PMF.pure_bind]
  exact step_tag

end Foundations.CSM
