import Definitions.Def_Foundations_SigmaORView
import Definitions.Def_Foundations_Impl_CarterWegman
import CslibFrontier.Probability.PMF.UniformPoint

/-! # Selecting a verifier with finitely many fair bits
The reduction guesses the binary encoding of a session. Excess guesses miss,
so the probability formula applies also to non-power-of-two session counts. -/
namespace Foundations.SigmaBitGuess
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal
noncomputable def trial {O : Type} (w r : ℕ) (D : PMF O) (pick : O → Option (Fin r)) :=
  ((SigmaORView.coins w).M.run []).bind fun bits => D.map fun o =>
    (pick o).any fun j => decide (bits = toBits w j.val)

theorem exact_guess {O : Type} (w r : ℕ) (D : PMF O)
    (pick : O → Option (Fin r)) :
    trial w r D pick true = (D.map (fun o => (pick o).isSome) true) * (2^w : ℝ≥0∞)⁻¹ := by
  unfold trial
  rw [SigmaORView.coins_run]
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro o
  rw [mul_assoc]
  congr 1
  cases ho : pick o with
  | none => simp [ho]
  | some j =>
    have hw := CarterWegman.uniformWord_apply (n:=w) (w:=toBits w j.val) (by simp)
    simp only [Function.comp_apply,ho,Option.any_some,Option.isSome_some,PMF.pure_apply_self,one_mul]
    change ((uniformWord w).bind (PMF.pure ∘ fun b => decide (b=toBits w j.val))) true = _
    rw [PMF.bind_pure_comp]
    rw [Probability.PMF.map_decide_eq_apply_true]
    exact hw

theorem no_alias (w r : ℕ) (cap : r ≤ 2^w) (i j : Fin r) :
    toBits w i.val = toBits w j.val ↔ i=j := by
  constructor
  · intro eq
    have e := congrArg val eq
    exact Fin.ext (by simpa only [ModArith.toBits_lt_val (lt_of_lt_of_le i.isLt cap),ModArith.toBits_lt_val (lt_of_lt_of_le j.isLt cap)] using e)
  · rintro rfl; rfl
/-- The smallest width supporting all sessions gives an exact dyadic loss
and is within a factor of two of the ideal uniform choice. -/
theorem bounded_loss {O : Type} (r : ℕ) (positive : 0<r) (D : PMF O)
    (pick : O → Option (Fin r)) :
    let w := (r-1).size
    r ≤ 2^w ∧ 2^w ≤ 2*r ∧ (∀ i j : Fin r, toBits w i.val=toBits w j.val ↔ i=j) ∧
    trial w r D pick true=(D.map (fun o => (pick o).isSome) true)*(2^w : ℝ≥0∞)⁻¹ ∧
    (SigmaORView.coins w).M.cost ≤ GGMHM.KM*(3*w+2)^2 := by
  dsimp only
  have cap := Nat.lt_size_self (r-1)
  have le : r ≤ 2^(r-1).size := by omega
  refine ⟨le,?_,no_alias _ r le,exact_guess _ r D pick,ShamirRoot.Stage.cost _⟩
  cases eq : (r-1).size with
  | zero => simp; omega
  | succ k =>
    have h : k < (r-1).size := by omega
    have := Nat.lt_size.mp h
    rw [pow_succ]; omega
end Foundations.SigmaBitGuess
