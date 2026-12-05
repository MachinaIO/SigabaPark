import Definitions.Def_Foundations_SigmaMultiExtract

/-! # Running the replay scheduler with a decreasing global counter
The scheduler checks the original success flag before starting each job. It
tests fresh challenges one at a time, stopping at the first different accepting
challenge or exhausting the remaining global allowance. -/
namespace Foundations.SigmaBudget
open SigmaMultiExtract SigmaSchedule
variable {C : Type} [Fintype C] [DecidableEq C] {B K : ℕ}

def scan (accept : C → Bool) : ℕ → List C → List C
  | 0,_ => []
  | _+1,[] => []
  | n+1,c::cs => c::(if accept c then [] else scan accept n cs)

def run (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (tapes : Fin B → Fin K → C) :
    List (Fin B) → ℕ → List (Fin B × C)
  | [],_ => []
  | j::js,n =>
    if n=0 then [] else if success h j then
      let seen := scan (fun c => decide (c≠h j) && success (Function.update h j c) j) n (List.ofFn (tapes j))
      seen.map (j,·) ++ run success h tapes js (n-seen.length)
    else run success h tapes js n

theorem scan_row (s : Finset C) (accept : C → Bool) (hs : ∀ c,accept c=true ↔ c∈s)
    (k : ℕ) (v : Fin k → C) (n : ℕ) :
    scan accept n (List.ofFn v) = (row s k v).take n := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases ha : accept (v 0)=true
      · simp [scan,List.ofFn_succ,row,ha,(hs _).mp ha]
      · simp [scan,List.ofFn_succ,row,ha,mt (hs _).mpr ha,ih]

theorem run_eq (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C)
    (js : List (Fin B)) (n : ℕ) :
    run success h v js n = (js.flatMap (jobs success h v)).take n := by
  induction js generalizing n with
  | nil => simp [run]
  | cons j js ih =>
    by_cases hn : n=0
    · simp [run,hn]
    by_cases hj : success h j=true
    · have law (c : C) : (decide (c≠h j) && success (Function.update h j c) j)=true ↔
          c∈(accepted success h j).erase (h j) := by simp [accepted]
      simp only [run,hn,ite_false,hj,ite_true,scan_row _ _ law,ih,List.length_take,List.flatMap_cons,
        jobs,List.take_append,List.length_map,List.map_take]
      congr 2
      omega
    · simp [run,hn,hj,ih,jobs]

theorem scheduled (success : (Fin B → C) → Fin B → Bool) (h : Fin B → C) (v : Fin B → Fin K → C) :
    run success h v (List.finRange B) K=trace success h v :=
  run_eq ..
end Foundations.SigmaBudget
