import Definitions.Def_Foundations_HORSTFrontier

/-! # Extracting compression inputs from a forged compact HORST proof

Follow the selected inconsistent leaf while the two child-digest pairs
agree. At the first difference return both ordered input pairs. -/
namespace Foundations.HORSTFrontierFinder
open HORST HORSTFrontier
variable {Y : Type} [DecidableEq Y]
abbrev Pair (Y : Type) := (Y × Y) × (Y × Y)

def find (h : Y × Y → Y) : (d : ℕ) → (s : Sel d) → (Index d → Y) → (Index d → Y) →
    Proof Y d s → Index d → Option (Pair Y)
  | 0,_,_,_,_,_ => none
  | d+1,s,ys,zs,a,i =>
    if hz : hits (d+1) s=0 then none else
    let p : Proof Y d (side s false) × Proof Y d (side s true) := cast (by rw [Proof,if_neg hz]) a
    let L := fun j => ys (Fin.cons false j)
    let R := fun j => ys (Fin.cons true j)
    let l := fun j => zs (Fin.cons false j)
    let r := fun j => zs (Fin.cons true j)
    let u := (read h d (side s false) p.1 l,read h d (side s true) p.2 r)
    let v := (tree h d L,tree h d R)
    if u=v then
      if i 0 then find h d (side s true) R r p.2 (Fin.tail i)
      else find h d (side s false) L l p.1 (Fin.tail i)
    else some (u,v)

def wins (h : Y × Y → Y) (o : Option (Pair Y)) := ∃ a, o=some a ∧ a.1≠a.2 ∧ h a.1=h a.2

theorem extracts (h : Y × Y → Y) : ∀ d (s : Sel d) (ys zs : Index d → Y)
    (a : Proof Y d s) (i : Index d), s i=true → zs i≠ys i →
    read h d s a zs=tree h d ys → wins h (find h d s ys zs a i)
  | 0,s,ys,zs,a,i,hi,hn,root => by
    have he : i=Fin.elim0 := funext (fun j => j.elim0)
    subst i;simp [HORSTFrontier.read,hi,tree,hn] at root
  | d+1,s,ys,zs,a,i,hi,hn,root => by
    have hz := (positive _ _ i hi).ne'
    let p : Proof Y d (side s false) × Proof Y d (side s true) := cast (by rw [Proof,if_neg hz]) a
    let x := fun b => tree h d (fun j => ys (Fin.cons b j))
    let u := read h d (side s false) p.1 (fun j => zs (Fin.cons false j))
    let v := read h d (side s true) p.2 (fun j => zs (Fin.cons true j))
    have hr : h (u,v)=h (x false,x true) := by simpa [HORSTFrontier.read,hz,tree,u,v,x,p] using root
    simp only [find,hz,↓reduceDIte]
    change wins h (if (u,v)=(x false,x true) then _ else _)
    split <;> rename_i equal
    · have hs : side s (i 0) (Fin.tail i)=true := by simpa [side] using hi
      cases hb : i 0
      · simp only [Bool.false_eq_true,ite_false]
        exact extracts h d _ _ _ p.1 (Fin.tail i) (by simpa [hb] using hs)
          (by simpa [←hb] using hn) (congrArg Prod.fst equal)
      · simp only [ite_true]
        exact extracts h d _ _ _ p.2 (Fin.tail i) (by simpa [hb] using hs)
          (by simpa [←hb] using hn) (congrArg Prod.snd equal)
    · exact ⟨_,rfl,equal,hr⟩
end Foundations.HORSTFrontierFinder
