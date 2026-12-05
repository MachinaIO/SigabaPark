import CslibFrontier.Crypto.Primitives.Hash.Sponge

/-! # Sponge collision witnesses in bidirectional transcripts
Forward edges are indexed by their inputs and inverse edges by their replies.
An inverse fresh reply cannot lie on either absorption path unless its
capacity is zero or collides with that of a forward reply. -/
namespace Foundations.SpongeTrace
open Cslib Cslib.Crypto Cslib.Crypto.Sponge
variable {R C : Type} [AddGroup R] [Zero C]
variable (P : R × C → R × C) (F I : R × C → Prop)

def cross := ∃ x y, F x ∧ I y ∧ (P x).2 = y.2
def invZero := ∃ x, I x ∧ x.2 = (0 : C)

theorem reachable (ms : List R) (cover : ∀ x, IsInput P ms x → F x ∨ I x)
    (hz : ¬ invZero I) (hc : ¬ cross P F I) :
    (∀ x, IsInput P ms x → F x) ∧
    ((absorb P ms).2 = 0 ∨ ∃ x, F x ∧ (P x).2 = (absorb P ms).2) := by
  induction ms using List.reverseRecOn with
  | nil =>
    refine ⟨?_,Or.inl rfl⟩
    rintro x ⟨a,m,b,he,_⟩
    have h := congrArg List.length he
    simp at h
  | append_singleton a m ih =>
    obtain ⟨prev,link⟩ := ih (fun x hx => cover x (hx.append_right [m]))
    let x := ((absorb P a).1+m,(absorb P a).2)
    have fx : F x := by
      rcases cover x (isInput_concat P a m) with h|h
      · exact h
      · rcases link with hl | ⟨y,fy,hy⟩
        · exact False.elim (hz ⟨x,h,hl⟩)
        · exact False.elim (hc ⟨y,x,fy,h,hy⟩)
    refine ⟨?_,Or.inr ⟨x,fx,by rw [absorb_concat]⟩⟩
    rintro z ⟨u,v,w,he,rfl⟩
    cases w using List.reverseRecOn with
    | nil =>
      obtain ⟨rfl,rfl⟩ : u = a ∧ v = m := by
        have ht := congrArg List.getLast? he
        have hu := congrArg List.dropLast he
        exact ⟨by simpa using hu.symm,by simpa using ht.symm⟩
      exact fx
    | append_singleton w l =>
      have heq : a ++ [m] = (u ++ v::w) ++ [l] := by
        simpa only [List.append_assoc,List.cons_append] using he
      have eq : a = u ++ v::w := by simpa only [List.dropLast_concat] using congrArg List.dropLast heq
      exact prev _ ⟨u,v,w,eq,rfl⟩

theorem bad {r c : ℕ} {O : Type} (hr : 0 < r)
    (π : Equiv.Perm (BitString r × BitString c)) (proj : BitString r × BitString c → O)
    (F I : BitString r × BitString c → Prop) (k : ℕ) {s t : List Bool} (hne : s ≠ t)
    (hit : hash π proj (k+1) s = hash π proj (k+1) t)
    (cover : ∀ x, (IsInput π (toBlocks r (pad r s)) x ∨ IsInput π (toBlocks r (pad r t)) x) → F x ∨ I x) :
    ImageCollision π proj F ∨ ZeroCapacity π F ∨ ImageCollision π Prod.snd F ∨
      invZero I ∨ cross π F I := by
  classical
  by_cases hz : invZero I
  · tauto
  by_cases hc : cross π F I
  · tauto
  have fs := (reachable π F I _ (fun x h => cover x (Or.inl h)) hz hc).1
  have ft := (reachable π F I _ (fun x h => cover x (Or.inr h)) hz hc).1
  have sub : ∀ x, (IsInput π (toBlocks r (pad r s)) x ∨ IsInput π (toBlocks r (pad r t)) x) → F x :=
    fun x h => h.elim (fs x) (ft x)
  rcases badEvent_of_hash_eq hr π proj k hne hit with h|h|h
  · exact Or.inl (h.mono sub)
  · exact Or.inr (Or.inl (h.mono sub))
  · exact Or.inr (Or.inr (Or.inl (h.mono sub)))
end Foundations.SpongeTrace
