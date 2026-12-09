import Definitions.Def_Foundations_ThresholdBLSGroupedSource
import Definitions.Def_Foundations_ThresholdBLSShamirSource
import Definitions.Def_Foundations_ThresholdBLSSolverBudget

/-! The two-stage grouped span game at arbitrary source-selected dimensions.
The oracle program runs the compiled kernel machine on the selected bitmap
before constructing its public view and forwarding adaptive requests. -/
namespace Foundations.ThresholdBLSGroupedGame
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSelection ThresholdBLSSource
open ThresholdBLSOracle ThresholdBLSSecurity
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (counts : (n d : ℕ) → Fin n → ℕ)
variable (mat : (n d : ℕ) → Row (counts n d) → ThresholdSpanSharing.Form (F P) (Fin d → F P))
noncomputable def launch (m : Machine) (x : W) := m.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) m.time x
noncomputable def withDirection (A : Adversary) (c : Choice) : Option (Fin c.d → F P) → W → ProbOracleComp Spec W :=
  Option.elim' (fun _ => pure []) (fun u => reduction P (mat c.n c.d) (grouped (counts c.n c.d))
    (ThresholdBLSGroupedSource.rows counts c) u (ThresholdBLSGroupedSource.client P counts A c))
noncomputable def round (A : Adversary) (c : Choice) :=
  ThresholdBLSPrefix.chooseClient (launch (ThresholdBLSGroupedSolve.machine (counts c.n c.d) (mat c.n c.d))
    (List.ofFn (fun i => decide (i∈c.coalition)))) (withDirection P counts mat A c ∘ ThresholdSpanCompleteSolver.decode P.val.q c.d)
theorem round_law (A : Adversary) (c : Choice) (Q : ℕ)
    (deny : ¬ThresholdSpanSharing.accepts (mat c.n c.d) (ThresholdBLSGroupedSource.rows counts c)) :
    ordinary P code Q (round P counts mat A c)=game P code (mat c.n c.d) (grouped (counts c.n c.d))
      (ThresholdBLSGroupedSource.rows counts c) (ThresholdBLSGroupedSource.client P counts A c) Q := by
  obtain ⟨u,run,hidden⟩ := ThresholdBLSGroupedSolve.run (counts c.n c.d) (mat c.n c.d) c.coalition deny
  rw [round,ThresholdBLSPrefix.mix]
  change ((ThresholdBLSGroupedSolve.machine _ _).run _).bind _=_
  rw [show (fun a => ordinary P code Q ((withDirection P counts mat A c ∘ ThresholdSpanCompleteSolver.decode P.val.q c.d) a))=
    (fun y => ordinary P code Q (withDirection P counts mat A c y)) ∘ ThresholdSpanCompleteSolver.decode P.val.q c.d from rfl,
    ← PMF.bind_map,run,PMF.pure_bind]
  apply reduction_law
  intro j
  exact hidden j.val (Finset.mem_filter.mp j.property).2

open Classical in
noncomputable def branch (A : Adversary) (R : ℕ) (c : Choice) : W → ProbOracleComp Spec W :=
  if R<∑ i,counts c.n c.d i ∨ ThresholdSpanSharing.accepts (mat c.n c.d) (ThresholdBLSGroupedSource.rows counts c)
  then (fun _ => pure []) else round P counts mat A c
noncomputable def simulator (A : Adversary) (cap : Limits) (R : ℕ) (x : W) :=
  ThresholdBLSPrefix.chooseClient (launch A.select x) (fun raw => (parse cap raw).elim
    (fun _ => pure []) (branch P counts mat A R))
theorem law (A : Adversary) (cap : Limits) (R : ℕ) (x : W) (Q : ℕ) :
    ordinary P code Q (simulator P counts mat A cap R x)=ThresholdBLSGroupedSource.experiment P code counts mat A cap R x Q := by
  classical
  rw [simulator,ThresholdBLSPrefix.mix,ThresholdBLSGroupedSource.agreement,start,PMF.bind_map]
  apply congrArg (PMF.bind (A.select.run x))
  funext raw
  cases h : parse cap raw with
  | none => simpa [Function.comp_def,h] using ThresholdBLSShamirSource.ordinary_abort P code Q
  | some c =>
    by_cases bad : R<∑ i,counts c.n c.d i ∨ ThresholdSpanSharing.accepts (mat c.n c.d) (ThresholdBLSGroupedSource.rows counts c)
    · simpa [Function.comp_def,h,branch,bad] using ThresholdBLSShamirSource.ordinary_abort P code Q
    · simpa [Function.comp_def,h,branch,bad] using round_law P code counts mat A c Q (fun h => bad (.inr h))
end Foundations.ThresholdBLSGroupedGame
