import Definitions.Def_Foundations_ThresholdSpanSharedSolver
import Definitions.Def_Foundations_ThresholdSpanFixedCost

/-! A clocked solver takes a packed augmented matrix, chooses the first
nonzero pivot at runtime, eliminates it and restores coordinates on return.
The status bit distinguishes inconsistent systems from empty solutions. -/
namespace Foundations.ThresholdSpanCompleteSolver
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanPackedRows ThresholdSpanSolverStep ThresholdSpanEliminate
variable {q m n : ℕ} [Fact q.Prime]
noncomputable def scan (q : ℕ) [Fact q.Prime] (m : ℕ) (sub noPivot : Stage) : List (Fin n) → Stage
  | [] => noPivot
  | j::js => ThresholdSpanRowBranch.select q m j.castSucc (pivotStep q m j sub) (scan q m sub noPivot js)
noncomputable def machine (q : ℕ) [Fact q.Prime] (n m : ℕ) : Stage := ThresholdSpanFixedLoop.machine q n m
theorem scan_run (rs : Fin (m+1) → Row (ZMod q) n) (sub noPivot : Stage) (js : List (Fin n)) :
    (scan q m sub noPivot js).M.run (encodeTuple [data rs]) =
      ((js.find? (fun j => decide ((rs 0).1 j≠0))).elim noPivot (fun j => pivotStep q m j sub)).M.run (encodeTuple [data rs]) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [scan,ThresholdSpanRowBranch.run]
    by_cases nz : (rs 0).1 j≠0 <;> simp [aug,nz,List.find?,ih]
theorem law (rs : Fin m → Row (ZMod q) n) : Runs (machine q n m) rs :=
  ThresholdSpanFixedLoop.law rs

noncomputable def decode (q n : ℕ) (w : List Bool) : Option (Fin n → ZMod q) :=
  let f := decodeTuple 2 w
  if (f.getD 0 []).headD false then some (LinearSigma.unpack q (W q) n (f.getD 1 [])) else none

theorem run (rs : Fin m → Row (ZMod q) n) :
    ((machine q n m).M.run (encodeTuple [data rs])).map (decode q n)=PMF.pure (solve (List.ofFn rs)) := by
  obtain ⟨ok,x,result,eq⟩ := law rs
  have sz : q≤2^(W q) := by have := Nat.lt_size_self q;change q≤2^(q.size+1);rw [pow_succ];omega
  have de : decodeTuple 2 (output ok x)=[[ok],PrimeShamirTapeSchemes.pack (W q) x] := decodeTuple_encodeTuple [_,_]
  rw [result,PMF.pure_map,eq]
  simp [decode,de,PrimeShamirTapeSchemes.unpack_pack sz]
end Foundations.ThresholdSpanCompleteSolver

namespace Foundations.ThresholdSpanSharedSolver

/-- The public packed solver has uniform polynomial cost in its matrix dimensions
and the bit length of the prime. -/
theorem cost_poly : ∃ c k : ℕ, ∀ q [Fact q.Prime] d m,
    (ThresholdSpanCompleteSolver.machine q d m).M.cost ≤ c * (m+d+q.size+1)^k :=
  ThresholdSpanFixedCost.uniform

end Foundations.ThresholdSpanSharedSolver
