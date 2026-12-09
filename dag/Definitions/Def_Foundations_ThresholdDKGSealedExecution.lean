import Definitions.Def_Foundations_ThresholdDKGDelivery

/-! An authenticated write-once secret bulletin board for DKG. The board
publishes the first t distinct verified submissions in arrival order as a set.
Before publication the environment sees only an empty public view; after
publication both the participant set and all submitted values are frozen. -/
namespace Foundations.ThresholdDKGSealedExecution
variable {N : ℕ} {A : Type}
abbrev Board (N : ℕ) (A : Type) := Fin N → Option A
def ids (s : Board N A) := Finset.univ.filter (fun i => (s i).isSome)
def empty : Board N A := fun _ => none

def deliver (t : ℕ) (verify : Fin N → A → Bool) (s : Board N A) (msg : Fin N × A) :=
  if (ids s).card<t ∧ (s msg.1).isNone ∧ verify msg.1 msg.2 then
    Function.update s msg.1 (some msg.2) else s

def publicView (t : ℕ) (s : Board N A) := if t≤(ids s).card then some s else none

theorem freeze (t : ℕ) (verify : Fin N → A → Bool) (s : Board N A) (ready : t≤(ids s).card)
    (xs : List (Fin N × A)) : xs.foldl (deliver t verify) s=s := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [deliver,Nat.not_lt.mpr ready,ih]

theorem valid_board (t : ℕ) (verify : Fin N → A → Bool) (xs : List (Fin N × A)) :
    let s := xs.foldl (deliver t verify) empty
    (ids s).card≤t ∧ ∀ i a,s i=some a → (i,a)∈xs ∧ verify i a=true := by
  have inv (l : List (Fin N × A)) (s : Board N A) (hs : (ids s).card≤t) :
      let r := l.foldl (deliver t verify) s
      (ids r).card≤t ∧ ∀ i a,r i=some a → s i=some a ∨ ((i,a)∈l ∧ verify i a=true) := by
    induction l generalizing s with
    | nil => exact ⟨hs,fun _ _ h => Or.inl h⟩
    | cons m l ih =>
      classical
      by_cases h : (ids s).card<t ∧ (s m.1).isNone ∧ verify m.1 m.2
      · let s' := Function.update s m.1 (some m.2)
        have he : deliver t verify s m=s' := if_pos h
        have same : ids s'=insert m.1 (ids s) := by
          ext i;by_cases hi : i=m.1 <;> simp [ids,s',hi]
        have cap : (ids s').card≤t := (same ▸ Finset.card_insert_le ..).trans h.1
        obtain ⟨size,auth⟩ := ih s' cap
        simp only [List.foldl_cons,he]
        refine ⟨size,?_⟩
        intro i a ha
        rcases auth i a ha with old|⟨mem,ok⟩
        · by_cases hi : i=m.1
          · subst i
            have eq : m.2=a := by simpa [s'] using old
            exact Or.inr ⟨by simpa [← eq],eq ▸ h.2.2⟩
          · exact Or.inl (by simpa [s',hi] using old)
        · exact Or.inr ⟨List.mem_cons_of_mem _ mem,ok⟩
      · have he : deliver t verify s m=s := if_neg h
        obtain ⟨size,auth⟩ := ih s hs
        simp only [List.foldl_cons,he]
        exact ⟨size,fun i a ha => (auth i a ha).imp_right (fun v => ⟨List.mem_cons_of_mem _ v.1,v.2⟩)⟩
  have h := inv xs empty (by simp [ids,empty])
  exact ⟨h.1,fun i a ha => (h.2 i a ha).resolve_left (by simp [empty])⟩

theorem released (t : ℕ) (verify : Fin N → A → Bool) (xs : List (Fin N × A)) (s : Board N A)
    (published : publicView t (xs.foldl (deliver t verify) empty)=some s)
    (L : Finset (Fin N)) (corrupt : L.card<t) :
    (ids s).card=t ∧ (∀ i a,s i=some a → (i,a)∈xs ∧ verify i a=true) ∧
    ∃ i∈ids s,i∉L := by
  unfold publicView at published
  split at published
  · next ready =>
    cases published
    obtain ⟨size,auth⟩ := valid_board t verify xs
    exact ⟨le_antisymm size ready,auth,ThresholdDealerSharing.honest_selected _ _ (corrupt.trans_le ready)⟩
  · contradiction

end Foundations.ThresholdDKGSealedExecution
