import Definitions.Def_Foundations_Game
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Uniform

namespace Foundations.ClockOTP
open Cslib Cslib.Probability
variable {Y : Type} [DecidableEq Y]

/-- Slots are the 30-second intervals since the shared epoch. The acceptance window
clips at slot zero. A token entered in an overlapping window is suppressed even
when the PRF happens to give the same word at several slots. -/
def slot (seconds : ℕ) := seconds/30
def window (i skew : ℕ) : Finset ℕ := Finset.Icc (i-skew) (i+skew)
def issue (f : ℕ → Y) (seconds : ℕ) := f (slot seconds)
abbrev History (Y : Type) := List (ℕ × Y)
def prune (i skew : ℕ) (s : History Y) : History Y :=
  s.filter fun e => decide (i ≤ e.1+2*skew)
def fresh (i skew : ℕ) (s : History Y) (v : Y) : Bool :=
  !(prune i skew s).any fun e => decide (e.2=v)
def check (f : ℕ → Y) (seconds skew : ℕ) (s : History Y) (v : Y) : Bool × History Y :=
  let i := slot seconds
  let cache := prune i skew s
  if fresh i skew s v && decide (∃ j∈window i skew, f j=v) then (true,(i,v)::cache) else (false,cache)

theorem slot_stable (i d : ℕ) (hd : d<30) : slot (30*i+d)=i := by unfold slot;omega
theorem window_card (i skew : ℕ) : (window i skew).card ≤ 2*skew+1 := by
  simp [window,Nat.card_Icc];omega
theorem honest (f : ℕ → Y) (token server skew : ℕ) (s : History Y)
    (lo : slot server-skew ≤ slot token) (hi : slot token ≤ slot server+skew)
    (unused : fresh (slot server) skew s (issue f token) = true) :
    check f server skew s (issue f token) =
      (true,(slot server,issue f token)::prune (slot server) skew s) := by
  have hit : ∃ j ∈ window (slot server) skew, f j = issue f token :=
    ⟨_,Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩
  simp [check,unused,hit]

theorem accepted_log (f : ℕ → Y) (t c : ℕ) (s : History Y) (v : Y)
    (ok : (check f t c s v).1=true) :
    (check f t c s v).2 = (slot t,v)::prune (slot t) c s := by
  simp only [check] at *; split at ok <;> simp_all

theorem retains (f : ℕ → Y) (t c seen : ℕ) (s : History Y) (w v : Y)
    (present : (seen,v) ∈ s) (alive : slot t≤seen+2*c) :
    (seen,v) ∈ (check f t c s w).2 := by
  have keep : (seen,v) ∈ prune (slot t) c s := by simp [prune,present,alive]
  simp only [check]; split <;> simp_all

theorem replay (f : ℕ → Y) (t c seen : ℕ) (s : History Y) (v : Y)
    (present : (seen,v) ∈ s) (alive : slot t ≤ seen+2*c) : (check f t c s v).1=false := by
  have keep : (seen,v) ∈ prune (slot t) c s := by simp [prune,present,alive]
  have busy : (prune (slot t) c s).any (fun e => decide (e.2=v)) = true :=
    List.any_eq_true.mpr ⟨_,keep,by simp⟩
  simp [check,fresh,busy]

def scan (v : Y) : List ℕ → OracleComp (fun _ : ℕ => Y) Bool
  | [] => pure false
  | j::js => do
    let y ← OracleComp.query j
    if y=v then return true else scan v js
noncomputable def test (seconds c : ℕ) (s : History Y) (v : Y) : OracleComp (fun _ : ℕ => Y) Bool :=
  if fresh (slot seconds) c s v then scan v (window (slot seconds) c).toList else pure false

theorem scan_cost (v : Y) (js : List ℕ) : (scan v js).IsQueryBounded js.length := by
  induction js with
  | nil => exact .pure _ _
  | cons j js ih => apply OracleComp.IsCostBounded.liftBind;intro y; split <;> first | exact ih | exact .pure _ _

theorem scan_law (f : ℕ → Y) (v : Y) (js : List ℕ) :
    OracleComp.interpret (fun j => PMF.pure (f j)) (scan v js) =
      PMF.pure (js.any fun j => decide (f j=v)) := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    simp only [scan,OracleComp.interpret_bind,OracleComp.interpret_query,PMF.monad_bind_eq_bind,PMF.pure_bind]
    by_cases h : f j=v <;> simp [h,ih]

theorem query_spec (f : ℕ → Y) (t c : ℕ) (s : History Y) (v : Y) :
    (test t c s v).IsQueryBounded (2*c+1) ∧
      OracleComp.interpret (fun j => PMF.pure (f j)) (test t c s v) = PMF.pure (check f t c s v).1 := by
  constructor
  · unfold test;split
    · exact (scan_cost ..).mono (by simpa using window_card (slot t) c)
    · exact .pure _ _
  · by_cases h : fresh (slot t) c s v = true
    · simp only [test,h,ite_true,scan_law,check,Bool.true_and]
      by_cases hh : ∃ j∈window (slot t) c, f j=v
      · simp only [hh,decide_true,ite_true];congr 1; simpa [List.any_eq_true] using hh
      · simp only [hh,decide_false,Bool.false_eq_true,ite_false];congr 1; simpa [List.any_eq_false] using hh
    · simp [test,check,h]
end Foundations.ClockOTP
