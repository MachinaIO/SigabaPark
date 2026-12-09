import Definitions.Def_Foundations_RainbowTableMultiplicity

/-! # Endpoint-collision accounting for online rainbow-table bounds

Boneh–Shoup §18.7. Given an arbitrary list of queried endpoints, count the
matching rows in the retained table with multiplicity. This term is necessary
when accounting for additional work per candidate row. No independence of
the endpoints or the online queries is assumed.
-/
namespace Foundations.RainbowTableEndpointCosts
open RainbowTable

def rowCount (rows : List (Word × Word)) (q : Word) := (rows.filter (fun r => r.2=q)).length
def total (rows : List (Word × Word)) (qs : List Word) := (qs.map (rowCount rows)).sum

theorem aggregate (rows : List (Word × Word)) (qs : List Word) :
    total rows qs ≤ qs.length * rows.length := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    change rowCount rows q + total rows qs ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ rows.length]
    exact Nat.add_le_add (List.length_filter_le ..) ih

theorem sharp (starts qs : List Word) (q : Word) (h : ∀ x ∈ qs, x=q) :
    total (starts.map (fun x => (x,q))) qs=qs.length*starts.length := by
  have eq : rowCount (starts.map (fun x => (x,q))) q=starts.length := by
    induction starts with
    | nil => rfl
    | cons x xs ih => simpa [rowCount,List.filter_cons] using congrArg Nat.succ ih
  induction qs with
  | nil => simp [total]
  | cons a qs ih =>
    have ha := h a (by simp)
    change rowCount _ a+total _ qs=_
    rw [ha,eq,ih (fun x hx => h x (by simp [hx])),List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Saturation is achievable by actual width-preserving precomputation
at every positive chain length, even when the start points are distinct. -/
theorem saturated_table (endpoint : Word) (starts : List Word) (t m : ℕ) :
    let rows := (prepare (fun _ _ => endpoint) (t+1) starts).1
    total rows (List.replicate m endpoint)=m*starts.length := by
  have endAt (j : ℕ) (x : Word) (t : ℕ) : (advance (fun _ _ => endpoint) j x (t+1)).1=endpoint := by
    induction t generalizing x j with
    | zero => rfl
    | succ t ih => exact ih (j+1) endpoint
  have table : (prepare (fun _ _ => endpoint) (t+1) starts).1=starts.map (fun x => (x,endpoint)) := by
    induction starts with
    | nil => rfl
    | cons x xs ih => simp [prepare,endAt,ih]
  intro rows
  dsimp only [rows]
  rw [table,sharp _ _ _ (by simp),List.length_replicate]

end Foundations.RainbowTableEndpointCosts
