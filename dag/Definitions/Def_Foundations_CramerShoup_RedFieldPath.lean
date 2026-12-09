import Definitions.Def_Foundations_CramerShoup_RedReady

/-! # Tape projections from flat and nested private-state packets -/
namespace Foundations.CSM.FieldPath
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
variable {n : ℕ}

inductive Direction | head | tail deriving DecidableEq

def follow (n : ℕ) : List Direction → List Bool → List Bool
  | [],x => x
  | .head::ps,x => follow n ps (scan n x).1
  | .tail::ps,x => follow n ps (scan n x).2

/-- Register 40 receives a payload during each scan and is cleared before return. -/
def step (o : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) (d : Direction) : Move n :=
  (Move.softRead 40 o (Ne.symm h40) (by decide) h41).seq <|
  match d with
  | .head => (Move.copy o 40).seq (Move.clear 40)
  | .tail => Move.clear 40

def walk (o : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) : List Direction → Move n
  | [] => Move.copy o o
  | d::ds => (step o h40 h41 d).seq (walk o h40 h41 ds)

def project (o src : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) (ds : List Direction) : Move n :=
  (Move.copy o src).seq (walk o h40 h41 ds)

theorem step_spec (o : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) (d : Direction) (s : Store 42)
    (hs : s 40 = []) (hd : s 41 = []) :
    (step (n := n) o h40 h41 d).ready s ∧ (step (n := n) o h40 h41 d).act s =
      Function.update s o (match d with | .head => (scan n (s o)).1 | .tail => (scan n (s o)).2) := by
  have hn := Ne.symm h40
  cases d <;> constructor
  all_goals first | simp [step,Move.seq,Move.softRead,Move.copy,Move.clear,hd] | skip
  all_goals
    funext j
    by_cases h : j = 40 <;> by_cases ho : j = o <;> simp_all [Function.update_apply]

theorem walk_spec (o : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) (ds : List Direction) (s : Store 42)
    (hs : s 40 = []) (hd : s 41 = []) :
    (walk (n := n) o h40 h41 ds).ready s ∧ (walk (n := n) o h40 h41 ds).act s =
      Function.update s o (follow n ds (s o)) := by
  induction ds generalizing s with
  | nil => simp [walk,Move.copy,follow]
  | cons d ds ih =>
    obtain ⟨hr,ha⟩ := step_spec (n := n) o h40 h41 d s hs hd
    cases d <;> simp only [walk,Move.seq,hr,ha,true_and,follow]
    all_goals
      apply And.intro
      · apply (ih _ (by simp [Ne.symm h40,hs]) (by simp [Ne.symm h41,hd])).1
      · rw [(ih _ (by simp [Ne.symm h40,hs]) (by simp [Ne.symm h41,hd])).2]; simp

theorem project_spec (o src : Fin 42) (h40 : o ≠ 40) (h41 : o ≠ 41) (ds : List Direction)
    (s : Store 42) (hs : s 40 = []) (hd : s 41 = []) :
    (project (n := n) o src h40 h41 ds).ready s ∧ (project (n := n) o src h40 h41 ds).act s =
      Function.update s o (follow n ds (s src)) := by
  have h := walk_spec (n := n) o h40 h41 ds (Function.update s o (s src))
    (by simp [Ne.symm h40,hs]) (by simp [Ne.symm h41,hd])
  simpa [project,Move.seq,Move.copy,Function.update_idem] using h

def field (i : ℕ) := List.replicate i Direction.tail ++ [.head]
def dropFields (i : ℕ) := List.replicate i Direction.tail

theorem follow_append (as bs : List Direction) (x : List Bool) :
    follow n (as ++ bs) x = follow n bs (follow n as x) := by
  induction as generalizing x with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [follow,ih]

theorem head_frame (x xs : List Bool) (hx : x.length < n) :
    follow n [.head] (MultiTapeTM.frame x ++ xs) = x := by simp [follow,scan_frame x xs n hx]
theorem tail_frame (ds : List Direction) (x xs : List Bool) (hx : x.length < n) :
    follow n (.tail::ds) (MultiTapeTM.frame x ++ xs) = follow n ds xs := by simp [follow,scan_frame x xs n hx]

end Foundations.CSM.FieldPath
