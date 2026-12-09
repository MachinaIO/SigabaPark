import Definitions.Def_Foundations_OAEPExposedDecryption

/-! # Eliminating private challenge checksums from exposed decryption
An issued message and seed uniquely determine the public ciphertext for
fixed masks. Searching the checksum addresses of issued challenges adds
no accepting decryption at any ciphertext that passes replay exclusion. -/
namespace Foundations.OAEPPlantedReplay
open ROM OAEPPlusROM OAEPChecksumSearch
abbrev Issued := List (Word × Word)
def checks (sa : Bool) (issued : Issued) := issued.map (fun rm => key sa rm.1 rm.2)
def images (sa : Bool) (G H T F : Word → Word) (issued : Issued) :=
  issued.map (fun rm => F (word sa G H T rm.1 rm.2))

theorem same_pair (sa : Bool) (w : Widths) (r m r' m' : Word)
    (hr : r.length=w.seed) (hm : m.length=w.msg)
    (hs : r'.length=w.seed) (hn : m'.length=w.msg)
    (eq : key sa r m=key sa r' m') : (r,m)=(r',m') := by
  have h := parsed sa w r m hr hm
  rw [eq,parsed sa w r' m' hs hn] at h
  exact Option.some.inj h.symm

theorem remove (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) (fresh : y∉images sa G H T F issued) :
    search sa w G H T F (checks sa issued++log) y=search sa w G H T F log y := by
  apply Option.ext
  intro m
  have unique := uniqueness sa w G H T F I ht inv
  rw [search_iff _ _ _ _ _ _ _ _ _ unique,search_iff _ _ _ _ _ _ _ _ _ unique]
  constructor
  · rintro ⟨r,hr,hm,h,eq⟩
    rcases List.mem_append.mp h with prior|pub
    · obtain ⟨⟨s,n⟩,hmem,he⟩ := List.mem_map.mp prior
      obtain ⟨hs,hn⟩ := ok _ hmem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same_pair sa w s n r m hs hn hr hm he)
      exact False.elim (fresh (List.mem_map.mpr ⟨_,hmem,eq⟩))
    · exact ⟨r,hr,hm,pub,eq⟩
  · rintro ⟨r,hr,hm,h,eq⟩
    exact ⟨r,hr,hm,List.mem_append_right _ h,eq⟩

theorem exposed (sa : Bool) (w : Widths) (G H T F I : Word → Word)
    (ht : ∀ k,(T k).length=w.tag)
    (inv : ∀ x : Word,x.length=w.msg+w.tag+w.seed → I (F x)=x)
    (issued : Issued) (ok : ∀ rm∈issued,rm.1.length=w.seed ∧ rm.2.length=w.msg)
    (log : List Word) (y : Word) (fresh : y∉images sa G H T F issued) :
    OAEPExposedDecryption.checked sa w G H T F I (checks sa issued++log) y =
      search sa w G H T F log y := by
  rw [←OAEPExposedDecryption.exact_search sa w G H T F I ht inv]
  exact remove sa w G H T F I ht inv issued ok log y fresh
end Foundations.OAEPPlantedReplay
