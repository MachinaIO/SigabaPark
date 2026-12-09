import Definitions.Def_Foundations_BLSAggregateScalarSpace
/-! # Output clock bound for an aggregate row correction -/
namespace Foundations.BLSAggregateRowSpace
open SigabaNeo Cslib ROM Pairing BLSArithmetic BLSAggregateWire
variable (P : Certified.Params)
open BLSAggregateScalarSpace (scalar_len)
set_option maxHeartbeats 30000
theorem bind_fits (n : ℕ) {α : Type} (d : PMF α) (f : α → PMF Word) (hf : ∀ a,BLSAggregateScalarSpace.Fits n (f a)) :
    BLSAggregateScalarSpace.Fits n (d.bind f) := by
  intro v hv
  obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hv
  exact hf a v ha
theorem branch {n : ℕ} (b : Bool) {f g : PMF Word}
    (hf : BLSAggregateScalarSpace.Fits n f) (hg : BLSAggregateScalarSpace.Fits n g) :
    BLSAggregateScalarSpace.Fits n (if b then f else g) := by cases b <;> first | exact hf | exact hg
theorem point (T : Transfer P) (pop : Bool) (r : Wire P) (acc : Word) :
    BLSAggregateScalarSpace.Fits (CurveScalar.machine P.val.curve P.val.q.log2).bound (row P T pop r acc) := by
  unfold row
  apply bind_fits
  intro base
  apply branch
  · apply bind_fits
    intro x
    exact scalar_len P 1 r.proof x
  · exact scalar_len P r.mask base acc
end Foundations.BLSAggregateRowSpace
