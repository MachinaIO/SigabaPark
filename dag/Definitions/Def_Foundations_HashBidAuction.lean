import Definitions.Def_Foundations_HashBid

/-! # Opening and auditing a posted sealed-bid auction
An entry is indexed by its already-authenticated bidder identity. Missing or
invalid openings are discarded. The result retains every bidder tied at the
highest accepted bid. -/
namespace Foundations.HashBidAuction
variable {ID C R : Type} [DecidableEq C]
structure Entry (ID C R : Type) where
  bidder : ID
  published : C
  opening : Option (ℕ × R)

def accepted (H : ℕ × R → C) (e : Entry ID C R) : Option (ID × ℕ) := do
  let p ← e.opening
  if H p = e.published then some (e.bidder,p.1) else none

def tally (H : ℕ × R → C) (board : List (Entry ID C R)) : List (ID × ℕ) :=
  let bids := board.filterMap (accepted H)
  bids.filter (fun z => bids.all (fun w => decide (w.2 ≤ z.2)))

theorem wins (H : ℕ × R → C) (board : List (Entry ID C R)) (id : ID) (m : ℕ) :
    (id,m) ∈ tally H board ↔
      (∃ e ∈ board, accepted H e = some (id,m)) ∧
      (∀ e ∈ board, ∀ i n, accepted H e = some (i,n) → n ≤ m) := by
  constructor
  · intro h
    obtain ⟨hm,hw⟩ := List.mem_filter.mp h
    refine ⟨List.mem_filterMap.mp hm,?_⟩
    intro e he i n hn
    have g := List.all_eq_true.mp hw (i,n) (List.mem_filterMap.mpr ⟨e,he,hn⟩)
    exact of_decide_eq_true g
  · rintro ⟨hm,hw⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_filterMap.mpr hm,List.all_eq_true.mpr ?_⟩
    rintro ⟨i,n⟩ h
    obtain ⟨e,he,hn⟩ := List.mem_filterMap.mp h
    exact decide_eq_true (hw _ he _ _ hn)

theorem equivocation (H : ℕ × R → C) (id : ID) (c : C) (m n : ℕ) (r s : R) (hne : m≠n)
    (h₁ : accepted H ⟨id,c,some (m,r)⟩ = some (id,m))
    (h₂ : accepted H ⟨id,c,some (n,s)⟩ = some (id,n)) :
    (m,r) ≠ (n,s) ∧ H (m,r) = H (n,s) := by
  have h (a : ℕ) (z : R) (hh : accepted H ⟨id,c,some (a,z)⟩ = some (id,a)) : H (a,z) = c := by
    by_contra he
    simp [accepted,he] at hh
  exact ⟨fun e => hne (congrArg Prod.fst e),(h _ _ h₁).trans (h _ _ h₂).symm⟩
end Foundations.HashBidAuction
