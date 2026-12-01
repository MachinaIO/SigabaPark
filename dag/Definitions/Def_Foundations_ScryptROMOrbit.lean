import Definitions.Def_Foundations_ScryptParallelROM
import CslibFrontier.Probability.PMF.Uniform

/-! # A fixed point in the printed Figure 18.6
For input zero, a self-index at the end of the pool sends the mixing phase
to the first chain word. A self-index there retains that word in every
remaining mixing round. We count the random-oracle trajectories realizing
this event without identifying a random function with independent repeated calls. -/
namespace Foundations.ScryptROMOrbit
open ScryptParallelROM Cslib.Probability.PMF

def oneQuery (n : ℕ) : Batch n where
  width := 1
  query := fun _ => 0
  saved := []
  finish := fun _ a => a 0

theorem fixed_point (n d : ℕ) (h : Word n → Word n) (hd : 0<d)
    (first : (h 0).toNat%(d+1)=1) (last : (h^[d] 0).toNat%(d+1)=d) :
    (oneQuery n).eval h = scrypt h 0 d ∧ (oneQuery n).memory = n := by
  let f := fun y : Word n => h (y ^^^ h^[y.toNat%(d+1)] 0)
  have enter : f (h^[d] 0) = h 0 := by dsimp only [f]; rw [last,BitVec.xor_self]; exact congrArg h (by apply BitVec.eq_of_toNat_eq; simp)
  have stay : f (h 0) = h 0 := by dsimp only [f]; rw [first,Function.iterate_one,BitVec.xor_self]; exact congrArg h (by apply BitVec.eq_of_toNat_eq; simp)
  change h 0 = f^[d] (h^[d] 0) ∧ _ = _
  constructor
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hk,Function.iterate_succ_apply,← hk,enter,Function.iterate_fixed stay]
  · simp [oneQuery,Batch.memory]

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

def orbit (x : X) (d : ℕ) (h : X → X) (i : Fin d) := h^[i.val+1] x

def previous (x : X) {d : ℕ} (w : Fin d → X) (i : Fin d) : X :=
  if hi : i.val=0 then x else w ⟨i.val-1,by omega⟩

theorem trajectory (x : X) (d : ℕ) (h : X → X) (w : Fin d → X) :
    orbit x d h = w ↔ (fun i => h (previous x w i)) = w := by
  constructor
  · rintro rfl
    funext i
    unfold previous orbit
    split
    · rename_i hi; simp [hi]
    · rename_i hi; rw [show i.val-1+1=i.val by omega,Function.iterate_succ_apply']
  · intro hw
    funext i
    rcases i with ⟨i,hi⟩
    induction i with
    | zero => simpa [orbit,previous] using congrFun hw ⟨0,hi⟩
    | succ j ih =>
      have hh := congrFun hw ⟨j+1,hi⟩
      change h^[j+1+1] x = _
      rw [Function.iterate_succ_apply',show h^[j+1] x = _ from ih (by omega)]
      simpa [previous] using hh

/-- For a collision-free list of queried inputs the exact eager-oracle
probability of its transcript coincides with that of independent uniform words. -/
theorem mass (x : X) (d : ℕ) (w : Fin d → X) (fresh : Function.Injective (previous x w)) :
    ((uniformOfFintype (X → X)).map (orbit x d)) w = uniformOfFintype (Fin d → X) w := by
  classical
  let e : Fin d ↪ X := ⟨previous x w,fresh⟩
  rw [← uniformOfFintype_pi_map_comp_embedding (α:=X) e]
  simp only [PMF.map_apply]
  apply tsum_congr
  intro h
  have eq : (w=orbit x d h) ↔ (w=fun i => h (e i)) := by
    rw [eq_comm (a:=w),trajectory,eq_comm]; rfl
  by_cases yes : w=orbit x d h
  · rw [if_pos yes,if_pos (eq.mp yes)]
  · rw [if_neg yes,if_neg (fun no => yes (eq.mpr no))]

end Foundations.ScryptROMOrbit
