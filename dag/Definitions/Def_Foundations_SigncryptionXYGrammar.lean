import Definitions.Def_Foundations_PKEHeaderAdmission
import Definitions.Def_Foundations_ROMSigncryption
import Definitions.Def_Foundations_GlueP_Bounded

/-! # Total wire admission for chosen-identity signcryption
Attack Games 13.5, 13.6 and 13.8 send four canonical frames to the
other-party encryption and decryption channels. This native recognizer
checks the peer identity length and the encryption message length. The
four bounds limit the generated grammar to polynomial cardinality. -/
namespace Foundations.SigncryptionXYGrammar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open PKE.HeaderAdmission MerkleTree.MTP.Pattern GGMHM GlueP ROM
abbrev Widths (Q : ℕ) := Fin 4 → Fin (Q+1)

def legal (p : Signcryption.Params) (enc : Bool) (a b d : ℕ) : Prop :=
  (if enc then b else a) ∈ p.idLens ∧ (enc=true → d∈p.msgLens)

noncomputable def patterns (p : Signcryption.Params) (enc : Bool) (Q : ℕ) : List Pat := by
  classical
  exact ((Finset.univ : Finset (Widths Q)).filter (fun v => legal p enc (v 0) (v 1) (v 3))).toList.map
    (fun v => shape [(v 0).val,(v 1).val,(v 2).val,(v 3).val])

def admitted (p : Signcryption.Params) (enc : Bool) (w : Word) : Prop :=
  ∃ a b c d : Word, w=encodeTuple [a,b,c,d] ∧ legal p enc a.length b.length d.length

theorem grammar (p : Signcryption.Params) (enc : Bool) (Q : ℕ) (w : Word) (hw : w.length≤Q) :
    ((patterns p enc Q).any (fun pat => fits pat w))=true ↔ admitted p enc w := by
  classical
  simp only [patterns,List.any_map,Function.comp_apply,List.any_eq_true,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and,shape_iff]
  constructor
  · rintro ⟨v,hv,ws,hl,rfl⟩
    rcases ws with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨_,_⟩⟩⟩⟩⟩ <;> simp at hl
    exact ⟨a,b,c,d,rfl,by simpa [hl.1,hl.2.1,hl.2.2.2] using hv⟩
  · rintro ⟨a,b,c,d,rfl,legal'⟩
    simp [GGM.length_encodeTuple'] at hw
    let v : Widths Q := ![⟨a.length,by omega⟩,⟨b.length,by omega⟩,⟨c.length,by omega⟩,⟨d.length,by omega⟩]
    exact ⟨v,legal',[a,b,c,d],rfl,rfl⟩

theorem weight (p : Signcryption.Params) (enc : Bool) (Q : ℕ) :
    (scan (patterns p enc Q)).pcount ≤ (5*(8*Q+4)+9)*(Q+1)^4+1 := by
  classical
  let V := (Finset.univ : Finset (Widths Q)).filter (fun v => legal p enc (v 0) (v 1) (v 3))
  have count : (patterns p enc Q).length≤(Q+1)^4 := by
    change (V.toList.map _).length≤_
    simp only [List.length_map,Finset.length_toList]
    simpa [Widths] using Finset.card_le_univ V
  have each (s : Pat) (hs : s∈patterns p enc Q) : s.length≤8*Q+4 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    have h (j : Fin 4) := (v j).isLt
    simp [shape,tuple,len_frame]
    omega
  have mass : ((patterns p enc Q).map List.length).sum ≤ (patterns p enc Q).length*(8*Q+4) := by
    generalize eq : patterns p enc Q=ps at *
    clear eq count
    induction ps with
    | nil => simp
    | cons a ps ih =>
      have h := each a (by simp)
      have tail := ih (fun s hs => each s (by simp [hs]))
      simp [Nat.add_mul];omega
  apply (scan_cost _).trans
  calc _ ≤ (5*(8*Q+4)+9)*(patterns p enc Q).length+1 := by nlinarith
       _ ≤ _ := by gcongr

end Foundations.SigncryptionXYGrammar
