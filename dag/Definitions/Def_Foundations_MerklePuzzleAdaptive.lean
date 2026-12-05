import Definitions.Def_Foundations_MerklePuzzleTranscript
import Definitions.Def_Foundations_PermutationDomains

/-! # Conditional symmetry after adaptive ideal-cipher queries

The observer starts with the public puzzle list and Bob's reply (or abort).
It chooses each forward or inverse ideal-cipher request using that transcript
and its entire earlier query log. For a fixed resulting view, unqueried key
labels can be permuted without changing that view.
-/
namespace Foundations.MerklePuzzleAdaptive
open MerklePuzzleTranscript PermutationDomains
abbrev Public (I M : Type) := (I → M × M × M) × Option M
abbrev View (K I M : Type) := Public I M × List (Entry K M)

noncomputable def view {K M I : Type} [Fintype K] [DecidableEq M] (zero : M)
    (label secret : I → M) (perm : Equiv.Perm I) (j : I) (ask : Public I M → Ask K M)
    (q : ℕ) (w : World K M I) : View K I M :=
  let pub := transcript zero label secret perm j w
  (pub,log (ask pub) w.1 q)

theorem fixed_log {K M : Type} (e : Equiv.Perm K) (ask : Ask K M) (E : Tables K M)
    (q : ℕ) (h : ∀ z ∈ log ask E q, e z.1 = z.1) :
    log ask (fun k => E (e.symm k)) q = log ask E q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have sub : ∀ z ∈ log ask E q, z ∈ log ask E (q+1) := by
      intro z hz; simp only [log]; split
      · exact hz
      · exact List.mem_cons_of_mem _ hz
    have prev := ih (fun z hz => h z (sub z hz))
    simp only [log,prev]
    split
    · rfl
    · rename_i a ha
      have mem : step E a ∈ log ask E (q+1) := by simp [log,ha]
      have fixed := h _ mem
      have key : (step E a).1 = a.1 := by rcases a with ⟨k,d,m⟩; cases d <;> rfl
      rw [key] at fixed
      have inv : e.symm a.1 = a.1 := (e.symm_apply_eq).2 fixed.symm
      simp [step,inv]

theorem view_fixed {K M I : Type} [Fintype K] [DecidableEq M] (e : Equiv.Perm K)
    (zero : M) (label secret : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (q : ℕ) (w : World K M I)
    (h : ∀ z ∈ (view zero label secret perm j ask q w).2, e z.1 = z.1) :
    view zero label secret perm j ask q (rename e w) = view zero label secret perm j ask q w := by
  unfold view; rw [transcript_rename]; exact Prod.ext rfl (fixed_log _ _ _ _ h)

end Foundations.MerklePuzzleAdaptive
