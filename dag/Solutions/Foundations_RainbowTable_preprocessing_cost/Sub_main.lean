import Definitions.Def_Foundations_RainbowTable

open Foundations.RainbowTable

theorem solution
    (n t : ℕ) (step : ℕ → Word → Word)
    (width : ∀ i w, w.length=n → (step i w).length=n)
    (starts : List Word) (hs : ∀ x ∈ starts, x.length=n) :
    (prepare step t starts).2 = starts.length*t ∧
      (serialize (prepare step t starts).1).length = starts.length*(2*n) := by
  induction starts with
  | nil => simp [prepare,serialize]
  | cons x xs ih =>
    have hx := hs x (List.mem_cons_self ..)
    have row := advance_spec n step width 0 x hx t
    have tail := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
    constructor
    · simp [prepare,row.2,tail.1,Nat.succ_mul,Nat.add_comm]
    · change (x ++ (advance step 0 x t).1 ++ serialize (prepare step t xs).1).length = _
      simp [row.1,hx,tail.2,Nat.succ_mul]; omega
