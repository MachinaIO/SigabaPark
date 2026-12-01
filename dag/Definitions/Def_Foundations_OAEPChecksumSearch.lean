import Definitions.Def_Foundations_OAEPTranscriptInverse

/-! # Public re-encryption from exposed checksum queries
For OAEP+ the checksum input is the seed followed by the message. SAEP+
uses the opposite order. After fixing the mask functions, an exposed
checksum query therefore supplies a complete re-encryption candidate.
The image test rejects malformed ciphertexts, including nonimages. -/
namespace Foundations.OAEPChecksumSearch
open ROM OAEPPlusROM

abbrev Witness := Word × Word
def key (sa : Bool) (r m : Word) := false :: true :: (if sa then m++r else r++m)
def splitKey (sa : Bool) (w : Widths) (k : Word) : Option Witness := do
  let false::true::xs := k | none
  if xs.length≠w.msg+w.seed then none else
    if sa then some (xs.drop w.msg,xs.take w.msg) else some (xs.take w.seed,xs.drop w.seed)

theorem parsed (sa : Bool) (w : Widths) (r m : Word) (hr : r.length=w.seed) (hm : m.length=w.msg) :
    splitKey sa w (key sa r m)=some (r,m) := by
  cases sa <;> simp [splitKey,key,←hr,←hm,Nat.add_comm]

theorem fields (sa : Bool) (w : Widths) (k : Word) (r m : Word)
    (hit : splitKey sa w k=some (r,m)) :
    r.length=w.seed ∧ m.length=w.msg ∧ k=key sa r m := by
  cases k with
  | nil => simp [splitKey] at hit
  | cons a k =>
    cases k with
    | nil => cases a <;> simp [splitKey] at hit
    | cons b xs =>
      cases a <;> cases b <;> try simp [splitKey] at hit
      cases sa <;> simp [splitKey] at hit <;> obtain ⟨hlen,rfl,rfl⟩ := hit <;>
        simp [key,hlen,Nat.add_comm] <;> omega

def word (sa : Bool) (G H T : Word → Word) (r m : Word) : Word :=
  let p := if sa then saep G T m r else oaep G H T m r
  p.1++p.2

def search (sa : Bool) (w : Widths) (G H T F : Word → Word) (log : List Word) (y : Word) :=
  ((log.filterMap (splitKey sa w)).find? fun rm => decide (F (word sa G H T rm.1 rm.2)=y)).map Prod.snd

theorem search_iff (sa : Bool) (w : Widths) (G H T F : Word → Word) (log : List Word) (y m : Word)
    (unique : ∀ r a s b : Word,r.length=w.seed → a.length=w.msg → s.length=w.seed → b.length=w.msg →
      F (word sa G H T r a)=F (word sa G H T s b) → a=b) :
    search sa w G H T F log y=some m ↔ ∃ r, r.length=w.seed ∧ m.length=w.msg ∧
      key sa r m∈log ∧ F (word sa G H T r m)=y := by
  let ws := log.filterMap (splitKey sa w)
  let P := fun rm : Witness => decide (F (word sa G H T rm.1 rm.2)=y)
  have spec (r m : Word) (hr : (r,m)∈ws) : r.length=w.seed ∧ m.length=w.msg ∧ key sa r m∈log := by
    obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp hr
    obtain ⟨a,b,rfl⟩ := fields sa w k r m eq
    exact And.intro a (And.intro b hk)
  change (ws.find? P).map Prod.snd=some m ↔ _
  constructor
  · intro h
    cases eq : ws.find? P with
    | none => simp [eq] at h
    | some v =>
      obtain ⟨r,b⟩ := v
      simp [eq] at h;subst b
      have hs := spec _ _ (List.mem_of_find?_eq_some eq)
      exact ⟨r,hs.1,hs.2.1,hs.2.2,by simpa [P] using (List.find?_some eq)⟩
  · rintro ⟨r,hr,hm,hk,hy⟩
    have hv : (r,m)∈ws := List.mem_filterMap.mpr ⟨_,hk,parsed sa w r m hr hm⟩
    cases eq : ws.find? P with
    | none =>
      have no := List.find?_eq_none.mp eq _ hv
      simp [P,hy] at no
    | some v =>
      obtain ⟨s,b⟩ := v
      have hs := spec _ _ (List.mem_of_find?_eq_some eq)
      have hy' : F (word sa G H T s b)=y := by simpa [P] using (List.find?_some eq)
      simp [unique s b r m hs.1 hs.2.1 hr hm (hy'.trans hy.symm)]

def read (sa : Bool) (w : Widths) (G H T : Word → Word) (x : Word) : Option Word :=
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  if sa then readSAEP w.msg G T s t else readOAEP w.msg G H T s t

theorem read_word (sa : Bool) (w : Widths) (G H T : Word → Word)
    (width : ∀ k,(T k).length=w.tag) (r m : Word) (hm : m.length=w.msg) :
    read sa w G H T (word sa G H T r m)=some m := by
  cases sa
  · have h : (oaep G H T m r).1.length=w.msg+w.tag := by simp [oaep,hm,width]
    simpa only [read,word,Bool.false_eq_true,if_false,List.take_left' h,List.drop_left' h] using
      (hm ▸ oaep_inverse G H T m r)
  · have h : (saep G T m r).1.length=w.msg+w.tag := by simp [saep,hm,width]
    simpa only [read,word,if_true,List.take_left' h,List.drop_left' h] using
      (hm ▸ saep_inverse G T m r)

theorem uniqueness (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (width : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (r a s b : Word) (hr : r.length=w.seed) (ha : a.length=w.msg) (hs : s.length=w.seed) (hb : b.length=w.msg)
    (eq : F (word sa G H T r a)=F (word sa G H T s b)) : a=b := by
  have len (u m : Word) (uLen : u.length=w.seed) (mLen : m.length=w.msg) :
      (word sa G H T u m).length=w.msg+w.tag+w.seed := by
    cases sa <;> simp [word,saep,oaep,width,uLen,mLen,Nat.add_assoc]
  have h := congrArg I eq
  rw [inv _ (len r a hr ha),inv _ (len s b hs hb)] at h
  have hh := congrArg (read sa w G H T) h
  simpa [read_word _ _ _ _ _ width _ _ ha,read_word _ _ _ _ _ width _ _ hb] using hh

end Foundations.OAEPChecksumSearch
