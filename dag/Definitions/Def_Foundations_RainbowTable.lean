import Definitions.Def_Foundations_Game

/-! # Rainbow-table storage and coverage

Boneh–Shoup v0.6, §18.7, pp. 742–746. Each retained row stores its two
fixed-width endpoint words. The public row count and word width fix all
field boundaries. Coverage counts the first t entries of each conceptual
row; repeated entries and mergers only lower the distinct count.
-/
namespace Foundations.RainbowTable
abbrev Word := List Bool

def serialize (rows : List (Word × Word)) : Word :=
  rows.flatMap (fun row => row.1 ++ row.2)

def cells (step : ℕ → Word → Word) (x : Word) (col : ℕ) : ℕ → List Word
  | 0 => []
  | t+1 => x :: cells step (step col x) (col+1) t

theorem cells_length (step : ℕ → Word → Word) (x : Word) (col t : ℕ) :
    (cells step x col t).length = t := by
  induction t generalizing x col <;> simp [cells, *]

end Foundations.RainbowTable

namespace Foundations.RainbowTable

/-- Evaluate successive column functions, counting each invocation once. -/
def advance (step : ℕ → Word → Word) (col : ℕ) (x : Word) : ℕ → Word × ℕ
  | 0 => (x,0)
  | t+1 => let out := advance step (col+1) (step col x) t
           (out.1,out.2+1)

/-- The first component is the stored endpoint list, the second is the number of
column-function evaluations spent generating it (including retained duplicates). -/
def prepare (step : ℕ → Word → Word) (t : ℕ) : List Word → List (Word × Word) × ℕ
  | [] => ([],0)
  | x::xs => let row := advance step 0 x t
             let tail := prepare step t xs
             ((x,row.1)::tail.1,row.2+tail.2)

theorem advance_spec (n : ℕ) (step : ℕ → Word → Word)
    (h : ∀ i w, w.length=n → (step i w).length=n) (col : ℕ) (x : Word)
    (hx : x.length=n) (t : ℕ) :
    (advance step col x t).1.length=n ∧ (advance step col x t).2=t := by
  induction t generalizing x col with
  | zero => exact ⟨hx,rfl⟩
  | succ t ih =>
    have prev := ih (col+1) (step col x) (h col x hx)
    exact ⟨prev.1,congrArg Nat.succ prev.2⟩

end Foundations.RainbowTable
