import Definitions.Def_Foundations_SchnorrID_SimNMain

/-!
# Schnorr identification: the oracle-free closed simulator exists

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760). **`machSim_exists'`** is the statement
of the theorem node `Foundations.SchnorrID.machSim_exists`: for all `P, p, ℓ` and every
impersonator `A : Machine 3`, the closed simulator `SimN.simN A ℓ Tc full` with
`Tc + 1 = min (4λ + 1) (A.time + 1)` and `full = (4λ + 1 ≤ A.time + 1)`, the stopping states
`stopN` and the clock `Tsim A ℓ Tc w` (`w = P.width`) meet the oracle-free specification `MachSim`
for every `α` (`SimN.machSimN`; the mirror word is `inA P p α` itself, or its first `A.time + 1`
bits), with `cost ≤ costK · cost A · (w + ℓ + 1)^costE`, `costK = 262440 · 607 · 636 + 136`,
`costE = 2` (`SimN.cost_simN_le`).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

theorem length_elt (P : DLog.ZpParams) (α : ℕ) : (P.elt α).length = P.width := by
  simp [DLog.ZpParams.elt, DLog.bitsLE]

theorem inA_eq (P : DLog.ZpParams) (p : ID.Params) (α : ℕ) :
    inA P p α = mirL (P.elt α) (4 * p.secBits) true := by
  rw [mirL_full p (P.elt α) (4 * p.secBits) rfl, inA, Schnorr.elt_eq]
  rfl

/-- The mirror word is the input of `A`, or its first `A.time + 1` bits. -/
theorem mirL_ok (P : DLog.ZpParams) (p : ID.Params) (A : Machine 3) (α : ℕ) :
    let Tc := min (4 * p.secBits + 1) (A.time + 1) - 1
    let full := decide (4 * p.secBits + 1 ≤ A.time + 1)
    mirL (P.elt α) Tc full = inA P p α ∨
      (mirL (P.elt α) Tc full = (inA P p α).take (A.time + 1) ∧ A.time + 1 < (inA P p α).length) := by
  intro Tc full
  rw [inA_eq]
  by_cases hf : 4 * p.secBits + 1 ≤ A.time + 1
  · left
    have h1 : full = true := by simp [full, hf]
    have h2 : Tc = 4 * p.secBits := by simp only [Tc]; omega
    rw [h1, h2]
  · right
    have h1 : full = false := by simp [full, hf]
    have h2 : Tc = A.time := by simp only [Tc]; omega
    rw [h1, h2]
    simp only [mirL, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · rw [List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.take_replicate]
      congr 1; omega
    · simp; omega

/-- **The oracle-free closed simulator exists** (the statement of `machSim_exists`). -/
theorem machSim_exists' :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ : ℕ) (A : Machine 3),
      ∃ (k : ℕ) (S : Type) (_ : Fintype S) (N : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ),
        (Machine.ofPTM N T).cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
        ∀ α, Nonempty (MachSim A (inA P p α) (P.elt α) ℓ N stop T) := by
  refine ⟨costK, costE, fun P p ℓ A => ?_⟩
  refine ⟨nT A.tapes, NS A ℓ (min (4 * p.secBits + 1) (A.time + 1) - 1), inferInstance,
    simN A ℓ (min (4 * p.secBits + 1) (A.time + 1) - 1) (decide (4 * p.secBits + 1 ≤ A.time + 1)),
    stopN, Tsim A ℓ (min (4 * p.secBits + 1) (A.time + 1) - 1) P.width,
    cost_simN_le A ℓ _ P.width _ (by omega), fun α => ?_⟩
  have h := machSimN A ℓ (min (4 * p.secBits + 1) (A.time + 1) - 1)
    (decide (4 * p.secBits + 1 ≤ A.time + 1)) (inA P p α) (P.elt α) (mirL_ok P p A α)
  rw [length_elt] at h
  exact ⟨h⟩

end SimN
end SchnorrID
end Foundations
