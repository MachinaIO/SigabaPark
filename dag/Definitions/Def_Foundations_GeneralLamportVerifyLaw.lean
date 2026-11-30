import Definitions.Def_Foundations_GeneralLamportMask

/-! Exact verification of an ordered Lamport subtuple. Padding by a public
dummy preimage reduces the variable-cardinality check to a fixed-width image
comparison, including for a proposed signature with invalid framing. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

def Accepts (w : ℕ) (f : List Bool → List Bool) (targets : List (List Bool)) (σ : List Bool) :=
  ∃ ss : List (List Bool), σ=encodeTuple ss ∧ (∀ x∈ss,x.length=w) ∧ ss.map f=targets

theorem exact_length {w : ℕ} {f : List Bool → List Bool} {ts : List (List Bool)} {σ : List Bool}
    (h : Accepts w f ts σ) : σ.length=ts.length*(2*w+1) := by
  obtain ⟨ss,rfl,hw,rfl⟩ := h
  rw [Glue.length_encodeTuple_eq _ w hw,List.length_map]

theorem honest (w : ℕ) (f : List Bool → List Bool) (xs : List (List Bool))
    (hw : ∀ x∈xs,x.length=w) (bs : List Bool) :
    Accepts w f (select bs (xs.map f)) (encodeTuple (select bs xs)) := by
  induction bs generalizing xs with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons b bs ih =>
    cases xs with
    | nil => exact ⟨[],rfl,by simp,rfl⟩
    | cons x xs =>
      obtain ⟨ss,he,hs,ht⟩ := ih xs (fun y hy => hw y (.tail _ hy))
      have e := encodeTuple_injective he
      subst ss
      cases b
      · exact ⟨_,rfl,hs,ht⟩
      · exact ⟨x::select bs xs,rfl,by simpa using And.intro (hw x (.head ..)) hs,
          by simpa [select] using congrArg (f x :: ·) ht⟩

theorem padded_iff (w : ℕ) (f : List Bool → List Bool) (ts : List (List Bool))
    (σ z : List Bool) (hz : z.length=w) (k : ℕ) :
    Accepts w f (List.replicate k (f z) ++ ts) (encodeTuple (List.replicate k z) ++ σ) ↔
      Accepts w f ts σ := by
  induction k with
  | zero => simp [encodeTuple_nil]
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,encodeTuple_cons,List.append_assoc]
    rw [← ih]
    constructor
    · rintro ⟨ss,he,hw,ht⟩
      cases ss with
      | nil => simp at ht
      | cons x xs =>
        have hframe : (MultiTapeTM.frame z).length=(MultiTapeTM.frame x).length := by
          rw [length_frame,length_frame,hz,hw x (.head ..)]
        have hat := congrArg (List.drop (MultiTapeTM.frame z).length) he
        rw [encodeTuple_cons,List.drop_left,hframe,List.drop_left] at hat
        exact ⟨xs,hat,fun y hy => hw y (.tail _ hy), (List.cons.inj ht).2⟩
    · rintro ⟨ss,he,hw,ht⟩
      exact ⟨z::ss,by rw [encodeTuple_cons,he],by simpa using And.intro hz hw,by simp [ht]⟩

end Foundations.GeneralLamport.Native
