import Definitions.Def_Foundations_SigmaOriginalClock

/-! Project the bounded physical queue to the remaining slots. A retry may
return any witness payload. Only its success bit changes the remaining jobs. -/
namespace Foundations.SigmaQueueShadow
open SigabaNeo Cslib SigmaReplayQueue SigmaReplayLoop
abbrev Word := List Bool
abbrev Pending := Word × Word
def pending (s : State) : Pending := (s.flags,s.jobs)
def update (j : ℕ) (w : Pending) (b : Bool) : Pending :=
  if w.1.headD false && b then (w.1.drop 1++[false],w.2.drop j++List.replicate j false) else w
noncomputable def loop (j : ℕ) (draw : Word → PMF Bool) : ℕ → Pending → PMF Pending
  | 0,w => PMF.pure w
  | k+1,w => (draw (w.2.take j)).bind fun b => loop j draw k (update j w b)
theorem project (j a : ℕ) (T : Word → PMF (Bool × Word)) (k : ℕ) (s : State) :
    (iterate (step j a T) k s).map pending=loop j (fun w => (T w).map Prod.fst) k (pending s) := by
  induction k generalizing s with
  | zero => simp [iterate,loop]
  | succ k ih =>
    simp only [iterate,step,PMF.map_bind,PMF.bind_map,loop,Function.comp_apply]
    apply congrArg (PMF.bind _)
    funext o
    rw [ih]
    have e : pending (next j a s o.1 o.2)=update j (pending s) o.1 := by
      unfold next update pending
      split <;> rfl
    rw [e];rfl
end Foundations.SigmaQueueShadow
