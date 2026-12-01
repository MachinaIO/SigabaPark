import Definitions.Def_Foundations_OAEPChecksumSearch

/-! # Trapdoor-free decryption with exposed padding checksums
Fix the three random functions. A checksum entry obtained from an
adversary query determines a message and seed. Re-encryption and a
public image comparison suffice for the exact restricted decryption
law, including arbitrary ciphertexts outside the image. -/
namespace Foundations.OAEPExposedDecryption
open ROM OAEPPlusROM OAEPChecksumSearch

def seed (sa : Bool) (w : Widths) (H : Word → Word) (x : Word) :=
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  if sa then t else OTP.xorWord t (H s)

theorem seed_word (sa : Bool) (w : Widths) (G H T : Word → Word)
    (ht : ∀ k,(T k).length=w.tag) (r m : Word) (hm : m.length=w.msg) :
    seed sa w H (word sa G H T r m)=r := by
  cases sa
  · have h : (oaep G H T m r).1.length=w.msg+w.tag := by simp [oaep,hm,ht]
    simp only [seed,word,Bool.false_eq_true,ite_false,List.take_left' h,List.drop_left' h]
    exact OTP.xorWord_xorWord_right ..
  · have h : (saep G T m r).1.length=w.msg+w.tag := by simp [saep,hm,ht]
    simp only [seed,word,ite_true,List.drop_left' h];rfl

theorem reencode (sa : Bool) (w : Widths) (G H T : Word → Word) (x m : Word)
    (hx : x.length=w.msg+w.tag+w.seed) (ok : read sa w G H T x=some m) :
    let r := seed sa w H x
    r.length=w.seed ∧ m.length=w.msg ∧ word sa G H T r m=x := by
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  have sl : s.length=w.msg+w.tag := by simp [s,hx]
  have tl : t.length=w.seed := by simp [t,hx]
  have split : s++t=x := List.take_append_drop ..
  cases sa
  · change readOAEP w.msg G H T s t=some m at ok
    let r := OTP.xorWord t (H s)
    let u := OTP.xorWord (s.take w.msg) (G r)
    change (if s.drop w.msg=T (r++u) then some u else none)=some m at ok
    split at ok <;> simp_all only [Option.some.injEq,reduceCtorEq]
    subst m
    have um : u.length=w.msg := by simp [u,sl]
    have left : OTP.xorWord u (G r)++T (r++u)=s := by
      rw [←‹s.drop w.msg=T (r++u)›];simp [u,OTP.xorWord_xorWord_right]
    refine ⟨by simp [seed,hx],um,?_⟩
    change (OTP.xorWord u (G r)++T (r++u))++OTP.xorWord r (H (OTP.xorWord u (G r)++T (r++u)))=x
    rw [left,show OTP.xorWord r (H s)=t from OTP.xorWord_xorWord_right ..,split]
  · change readSAEP w.msg G T s t=some m at ok
    let u := OTP.xorWord s (G t)
    change (if u.drop w.msg=T (u.take w.msg++t) then some (u.take w.msg) else none)=some m at ok
    split at ok <;> simp_all only [Option.some.injEq,reduceCtorEq]
    subst m
    refine ⟨tl,by simp [u,sl],?_⟩
    change OTP.xorWord (u.take w.msg++T (u.take w.msg++t)) (G t)++t=x
    rw [←‹u.drop w.msg=T (u.take w.msg++t)›,List.take_append_drop,show OTP.xorWord u (G t)=s from
      OTP.xorWord_xorWord_right ..,split]

def checked (sa : Bool) (w : Widths) (G H T F I : Word → Word) (log : List Word) (y : Word) :=
  let x := I y
  if x.length=w.msg+w.tag+w.seed ∧ F x=y then do
    let m ← read sa w G H T x
    if key sa (seed sa w H x) m∈log then some m else none
  else none

theorem exact_search (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (log : List Word) (y : Word) :
    search sa w G H T F log y=checked sa w G H T F I log y := by
  apply Option.ext
  intro m
  rw [search_iff _ _ _ _ _ _ _ _ _ (uniqueness _ _ _ _ _ _ _ ht inv)]
  constructor
  · rintro ⟨r,hr,hm,hlog,hy⟩
    let x := word sa G H T r m
    have len : x.length=w.msg+w.tag+w.seed := by cases sa <;> simp [x,word,oaep,saep,ht,hr,hm,Nat.add_assoc]
    have image : F x=y := hy
    have pre : I y=x := image ▸ inv x len
    simp [checked,pre,len,image,x,read_word sa w G H T ht r m hm,seed_word sa w G H T ht r m hm,hlog]
  · intro h
    dsimp only [checked] at h
    split at h
    · rename_i ok
      cases result : read sa w G H T (I y) with
      | none => simp [result] at h
      | some v =>
        simp only [result,Option.bind_some] at h
        change (if key sa (seed sa w H (I y)) v∈log then some v else none)=some m at h
        split at h <;> simp_all only [Option.some.injEq,reduceCtorEq]
        obtain ⟨hr,hm,re⟩ := reencode sa w G H T (I y) _ ok.1 result
        exact ⟨_,hr,hm,by assumption,by rw [re,ok.2]⟩
    · contradiction
end Foundations.OAEPExposedDecryption
