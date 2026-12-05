import Definitions.Def_Foundations_OAEPTranscriptInverse

/-! # Trapdoor-free guarded decryption from exposed mask bindings
The public search checks each pair against the public image. Only pairs
of the specified widths can contribute a candidate. -/
namespace Foundations.OAEPGuardedSearch
open ROM OAEPTranscriptInverse

def candidates (h z : ℕ) (seeds rights : List Word) (H : Word → Word) :=
  pairs (seeds.filter fun r => r.length=h)
    ((rights.filter fun v => v.length=z).map fun v => (v,H v)) (oaep h z)

def decryptPublic (h z : ℕ) (d : Word) (F H W : Word → Word) (seeds rights : List Word) (y : Word) := do
  let x ← search F (fun u => (OAEPData.split h z u).isSome) y (candidates h z seeds rights H)
  let (t,v) ← OAEPData.split h z x
  OAEPData.read z d (OTP.xorWord v (W (OTP.xorWord t (H v))))

def checked (h z : ℕ) (d : Word) (F I H W : Word → Word) (seeds rights : List Word) (y : Word) := do
  let (t,v) ← OAEPData.split h z (I y)
  let r := OTP.xorWord t (H v)
  if F (I y)=y ∧ r∈seeds ∧ v∈rights then OAEPData.read z d (OTP.xorWord v (W r)) else none

theorem split_spec (h z : ℕ) (x t v : Word) (ok : OAEPData.split h z x=some (t,v)) :
    t.length=h ∧ v.length=z ∧ x=OAEPData.word h z (t,v) := by
  unfold OAEPData.split at ok
  split at ok
  · rename_i valid
    cases ok
    obtain ⟨len,pref⟩ := valid
    refine ⟨by simp [len];omega,by simp [len],?_⟩
    change x=List.replicate 8 false ++ (x.drop 8).take h ++ x.drop (8+h)
    rw [←pref,List.append_assoc,←List.drop_drop,List.take_append_drop,List.take_append_drop]
  · contradiction

theorem exact_search (h z : ℕ) (d : Word) (F I H W : Word → Word)
    (inv : ∀ x,(OAEPData.split h z x).isSome=true → I (F x)=x)
    (seeds rights : List Word) (y : Word) :
    decryptPublic h z d F H W seeds rights y=checked h z d F I H W seeds rights y := by
  classical
  let cs := candidates h z seeds rights H
  let valid := fun u => (OAEPData.split h z u).isSome
  cases s : search F valid y cs with
  | some x =>
    obtain ⟨pre,image⟩ := correct F I valid inv y cs x s
    have member := List.mem_of_find?_eq_some s
    obtain ⟨vh,hvh,hm⟩ := List.mem_flatMap.mp member
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hvh
    obtain ⟨inV,lenV⟩ := List.mem_filter.mp hv
    obtain ⟨inR,lenR⟩ := List.mem_filter.mp hr
    have tv := OAEPData.split_word h z (OTP.xorWord r (H v)) v
      (by simpa using of_decide_eq_true lenR) (of_decide_eq_true lenV)
    change OAEPData.word h z (OTP.xorWord r (H v),v)=x at eq
    rw [eq] at tv
    change Option.bind (search F valid y cs) _=_
    rw [s]
    simp [checked,←pre,image,tv,OTP.xorWord_xorWord_right,inV,inR]
  | none =>
    change Option.bind (search F valid y cs) _=_
    rw [s];simp only [Option.bind_none]
    unfold checked
    cases tv : OAEPData.split h z (I y) with
    | none => rfl
    | some tv' =>
      obtain ⟨t,v⟩ := tv'
      change none = (if F (I y)=y ∧ OTP.xorWord t (H v)∈seeds ∧ v∈rights then _ else none)
      split
      · rename_i yes
        obtain ⟨image,rin,vin⟩ := yes
        obtain ⟨ht,hv,re⟩ := split_spec h z _ _ _ tv
        let r := OTP.xorWord t (H v)
        have hr : r.length=h := by simp [r,ht]
        have hyp := mem r v (H v) (seeds.filter fun w => w.length=h)
          ((rights.filter fun w => w.length=z).map fun v => (v,H v)) (oaep h z)
          (List.mem_filter.mpr ⟨rin,decide_eq_true hr⟩)
          (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨vin,decide_eq_true hv⟩,rfl⟩)
        have inc : I y∈cs := by simpa only [cs,candidates,oaep,r,OTP.xorWord_xorWord_right,←re] using hyp
        have ok := finds F I valid inv (I y) cs (by simp [valid,tv]) inc
        rw [image,s] at ok
        contradiction
      · rfl
end Foundations.OAEPGuardedSearch
