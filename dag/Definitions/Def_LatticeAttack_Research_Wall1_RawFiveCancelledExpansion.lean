import Definitions.Def_LatticeAttack_Research_Wall1_BaselineLogSupportZero

set_option autoImplicit true

/-! Exact cancelled finite expansion of actual five-input support coefficients through degree 24. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset PowerSeries ControlledPlane TerminalProjection TripleHitSeries FiveEventSeriesBridge
open FiveSeriesDefectExpansion ExactSupportReconstruction
open scoped Classical

/-- All pair-independence and baseline-cancellation conditions are discharged for actual inputs. -/
theorem raw_five_cancelled_expansion {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k)) (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664)
    (n : ℕ) (hn : n ≤ 24) :
    let p := fun i ↦ eventProbability (fun x : Sample × Column ↦ inputHit hk T x.1 x.2 (s i))
    let m := jointMoment (fun i (x : Sample × Column) ↦ inputHit hk T x.1 x.2 (s i))
    rawExactSupport hk T n (univ.image s) =
      ∑ r ∈ range 9, coeff r (PowerSeries.log ℝ) *
        ∑ a ∈ defectTuples univ r, tupleWeight p m a * coeff n (cancelledTupleSeries p univ a) := by
  dsimp only
  rw [rawExactSupport, exactSupport_image _ s hs]
  change exactSupport (fun A ↦ coeff n (logOf (inputHitSeries hk T (A.image s)))) univ = _
  rw [exactSupport_log_eq_log_defect
    (fun i ↦ eventProbability (fun x : Sample × Column ↦ inputHit hk T x.1 x.2 (s i)))
    _ univ (by decide) n]
  apply exactSupport_log_defect_tuple_sum
  · exact fun A j ↦ inputHitSeries_five_coeff hk T s hs hc A j
  · exact hn

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_five_cancelled_expansion
