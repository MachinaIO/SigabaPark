import Definitions.Def_Foundations_IBESelectiveReplay
/-! # Averaging the selective guess and charging collisions
The average is over any finite coin space for the coupled games. Scores
are signed distinguishing scores. An abort has score zero, as implemented
by an independent fair output bit in a bit-guess game. -/
namespace Foundations.IBEReplayBound
open IBESelectiveReplay
variable {Ω I D : Type} [Fintype Ω] [DecidableEq I] [DecidableEq D] {n : ℕ}
def score (s : Option ℚ) := s.getD 0
theorem filter_score (tape : Fin n → D) (j : Fin n) (ops : List (Action n))
    (ch : Action.challenge j ∈ ops) (legal : ∀ op ∈ ops, admissible j op) (z : ℚ) :
    |z - ∑ g : Fin n, (if ops.all (allowed tape g) then z else 0)| ≤
      if Function.Injective tape then 0 else |z| := by
  classical
  have only (g : Fin n) (h : ops.all (allowed tape g)=true) : g=j := by
    simpa [allowed,eq_comm] using (List.all_eq_true.mp h _ ch)
  rw [Finset.sum_eq_single j]
  · by_cases hi : Function.Injective tape
    · simp [hi,(unique_guess tape hi j j ops ch legal).mpr rfl]
    · cases h : ops.all (allowed tape j) <;> simp [hi,h]
  · intro g _ h
    simp [Bool.eq_false_iff.mpr (fun ha => h (only g ha))]
  · simp
theorem signed_bound (base : Ω → Base D) (tape : Ω → Fin n → D)
    (client : Ω → Client I ℚ) (initial : State I) (prob : Ω → ℚ) (hp : ∀ u,0≤prob u)
    (out : Ω → ℚ) (ops : Ω → List (Action n)) (slot : Ω → Fin n)
    (run : ∀ u, real (base u) (tape u) (client u) initial=some (out u,ops u))
    (ch : ∀ u, Action.challenge (slot u) ∈ ops u)
    (legal : ∀ u op, op ∈ ops u → admissible (slot u) op) :
    |(∑ u,prob u*out u) - ∑ u, prob u * ∑ g : Fin n, score (selective (base u) (tape u) g (client u) initial)| ≤
      ∑ u, prob u * (if Function.Injective (tape u) then 0 else |out u|) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp u)]
  apply mul_le_mul_of_nonneg_left _ (hp u)
  have reduce (g : Fin n) : score (selective (base u) (tape u) g (client u) initial) =
      if (ops u).all (allowed (tape u) g) then out u else 0 := by
    rw [coupling,run]
    change score (if (ops u).all (allowed (tape u) g) then some (out u) else none) = _
    cases (ops u).all (allowed (tape u) g) <;> rfl
  simpa only [reduce] using filter_score (tape u) (slot u) (ops u) (ch u) (legal u) (out u)
end Foundations.IBEReplayBound
