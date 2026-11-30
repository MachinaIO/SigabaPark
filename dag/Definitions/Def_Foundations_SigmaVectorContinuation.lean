import Definitions.Def_Foundations_SigmaScalarDraw
import Definitions.Def_Foundations_LinearSigma_Plumbing
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Compiled randomness prefix for a transcript or DDH test

A framed scratch field receives all fair coins in one call; the DDH instance,
transcript, or public statement in the remaining fields is preserved. The
downstream machine may randomize and dependence on its actual cost is linear. -/
namespace Foundations.SigmaVectorContinuation
open SigabaNeo Cslib LinearSigma LinearSigma.Generic Probability.PMF
open Turing.MultiTapeTM
noncomputable def machine (n t cap : ℕ) (D : Machine) :=
  (Carry.onFirst (bits (t*n)) cap).andThenLin D

theorem uniform_cost : ∃ K : ℕ, ∀ n t cap (D : Machine),
    (machine n t cap D).cost ≤ K*(cap+1)*(t*n+1)^4*D.cost := by
  refine ⟨500000*15921404*TDFExchange.routeK,?_⟩
  intro n t cap D
  have h := (Machine.cost_andThenLin_le_mul _ D).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le (bits (t*n)) cap)))
  apply h.trans
  have hf : Carry.onFirstFactor cap ≤ 15921404*(cap+1) := by unfold Carry.onFirstFactor; omega
  calc _ ≤ 500000*(15921404*(cap+1)*(TDFExchange.routeK*(t*n+1)^4))*D.cost := by
            gcongr; apply bits_cost
       _ = _ := by ring

theorem draws_iid (q t n : ℕ) : draws q t n = iid (draw q t) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [draws,iid,ih]

theorem approximation {q : ℕ} [NeZero q] (t n cap : ℕ) (D : Machine) (rest : Word)
    (hcap : (frame []++rest).length ≤ cap) {Y : Type} [Fintype Y] (read : Word → Y)
    (next : (Fin n → ZMod q) → PMF Y)
    (interpret : ∀ w : Word, w.length=t*n →
      (D.run (frame w++rest)).map read = next (unpack q t n w)) :
    dist (((machine n t cap D).run (frame []++rest)).map read)
      ((uniformOfFintype (Fin n → ZMod q)).bind next) ≤
        n*(((2^t % q : ℕ) : ℝ)/(2:ℝ)^t) := by
  rw [machine,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ hcap,bits_run,PMF.bind_map,PMF.map_bind]
  have he : ((BitString.uniformList (t*n)).bind fun w => (D.run (frame w++rest)).map read) =
      (draws q t n).bind next := by
    rw [← unpack_uniform,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    exact interpret w (BitString.length_of_mem_support_uniformList hw)
  simp only [Function.comp_def] at *
  rw [he,draws_iid,← iid_uniformOfFintype]
  apply (dist_bind_le ..).trans
  exact (dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (Nat.cast_nonneg n))

end Foundations.SigmaVectorContinuation
