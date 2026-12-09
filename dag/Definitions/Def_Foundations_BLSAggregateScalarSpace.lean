import Definitions.Def_Foundations_BLSAggregateWire
/-! # Output bound for the scalar call in aggregate correction -/
namespace Foundations.BLSAggregateScalarSpace
open SigabaNeo Cslib ROM Pairing BLSArithmetic BLSAggregateWire ShamirRoot
def Fits (n : ℕ) (d : PMF Word) := ∀ v∈d.support,v.length≤n
theorem fitsStage (s : Stage) (u : Word) : Fits s.bound (s.M.run u) :=
  fun v h => (MLoop.length_le_time_of_mem_run s.M u v h).trans (s.M.time_le_cost.trans s.cost)
theorem scalar_len (P : Certified.Params) (c : F P) (base acc : Word) :
    Fits (CurveScalar.machine P.val.curve P.val.q.log2).bound (linearCall P c base acc) := by
  unfold linearCall
  exact fitsStage _ _
end Foundations.BLSAggregateScalarSpace
