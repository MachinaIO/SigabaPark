import Definitions.Def_LatticeAttack_Research_Wall1_FiveEventSeriesBridge
import Definitions.Def_LatticeAttack_Research_Wall1_ExactSupportImage
import Definitions.Def_LatticeAttack_Research_Wall1_RawFourHitPolynomial

set_option autoImplicit true

/-! The actual five-input hit series realizes the pair-factorized subset-moment model. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset PowerSeries ControlledPlane TerminalProjection TripleHitSeries
open FiveEventSeriesBridge FiveSupportLogPolynomial
open scoped Classical

/-- Reindexing distinct actual input labels preserves the entire generating series. -/
theorem inputHitSeries_image_five {k : ℕ} (hk : k ≤ 512) (T : Finset (Candidate k))
    (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s) (S : Finset (Fin 5)) :
    inputHitSeries hk T (S.image s) =
      eventSeries (fun i (p : Sample × Column) ↦ inputHit hk T p.1 p.2 (s i)) S := by
  unfold inputHitSeries eventSeries
  congr 1
  funext p
  exact prod_image (fun i _ j _ he ↦ hs he)

/-- Only the already proved centered two-input independence is used in this coefficient bridge. -/
theorem inputHitSeries_five_coeff {k : ℕ} (hk : k ≤ 512) (T : Finset (Candidate k))
    (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664)
    (S : Finset (Fin 5)) (n : ℕ) :
    coeff n (inputHitSeries hk T (S.image s)) =
      supportCoeff
        (fun i ↦ eventProbability (fun p : Sample × Column ↦ inputHit hk T p.1 p.2 (s i)))
        (jointMoment (fun i (p : Sample × Column) ↦ inputHit hk T p.1 p.2 (s i))) S n := by
  rw [inputHitSeries_image_five hk T s hs S]
  apply eventSeries_coeff
  intro i j hij
  exact inputHit_pair_probability hk T _ _ (hc i) (hc j) (hs.ne hij)

/-- The actual fifth exact-support coefficient equals the explicit corrected joint-moment formula. -/
theorem rawExactSupport_five_eq_corrected {k : ℕ} (hk : k ≤ 512)
    (T : Finset (Candidate k)) (s : Fin 5 → Fin k → ℤ) (hs : Function.Injective s)
    (hc : ∀ j i, -1664 ≤ s j i ∧ s j i ≤ 1664) :
    let p := fun i ↦ eventProbability (fun x : Sample × Column ↦ inputHit hk T x.1 x.2 (s i))
    let m := jointMoment (fun i (x : Sample × Column) ↦ inputHit hk T x.1 x.2 (s i))
    rawExactSupport hk T 5 (({0,1,2,3,4} : Finset (Fin 5)).image s) =
      defect p m {0,1,2,3,4} -
        (p 0 * defect p m {1,2,3,4} + p 1 * defect p m {0,2,3,4} +
         p 2 * defect p m {0,1,3,4} + p 3 * defect p m {0,1,2,4} +
         p 4 * defect p m {0,1,2,3}) +
        (p 0*p 1*defect p m {2,3,4} + p 0*p 2*defect p m {1,3,4} +
         p 0*p 3*defect p m {1,2,4} + p 0*p 4*defect p m {1,2,3} +
         p 1*p 2*defect p m {0,3,4} + p 1*p 3*defect p m {0,2,4} +
         p 1*p 4*defect p m {0,2,3} + p 2*p 3*defect p m {0,1,4} +
         p 2*p 4*defect p m {0,1,3} + p 3*p 4*defect p m {0,1,2}) := by
  dsimp only
  unfold rawExactSupport
  refine (ExactSupportReconstruction.exactSupport_image
    (rawInputLogCoeff hk T 5) s hs ({0,1,2,3,4} : Finset (Fin 5))).trans ?_
  change ExactSupportReconstruction.exactSupport
    (fun A ↦ coeff 5 (logOf (inputHitSeries hk T (A.image s)))) {0,1,2,3,4} = _
  apply exactSupport_formal_log_five
  · intro A
    exact inputHitSeries_constant hk T (A.image s)
  · intro A n
    exact inputHitSeries_five_coeff hk T s hs hc A n

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.inputHitSeries_five_coeff
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.rawExactSupport_five_eq_corrected
