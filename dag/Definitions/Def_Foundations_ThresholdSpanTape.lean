import Definitions.Def_Foundations_PrimeShamirTapePrivacy
import Definitions.Def_Foundations_ThresholdSpanSharing

/-! Machine implementation for prime-field span programs with N scalar rows
and k random coordinates. Qualified coalitions use a public enumeration of
their rows and a coefficient vector from the span relation. -/
namespace Foundations.ThresholdSpanTape
open SigabaNeo Cslib SigabaNeo.Lattices.Algo PrimeShamirWords PrimeShamirTapeSchemes
open scoped ENNReal
variable {q k N : ℕ} [Fact q.Prime]
abbrev Linear (q k : ℕ) [Fact q.Prime] := ThresholdSpanSharing.Form (ZMod q) (Fin k → ZMod q)

noncomputable def coefficients (L : Linear q k) : Form q k :=
  (L (1,0),fun i => L (0,Pi.single i 1))

theorem coefficients_eval (L : Linear q k) (a : ZMod q) (r : Fin k → ZMod q) :
    eval (coefficients L) a r = L (a,r) := by
  have hv : a • ((1,0) : ZMod q × (Fin k → ZMod q)) +
      ∑ i : Fin k, r i • ((0,Pi.single i 1) : ZMod q × (Fin k → ZMod q)) = (a,r) := by
    ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have h := congrArg L hv
  rw [map_add,map_sum,map_smul] at h
  simp_rw [map_smul] at h
  simpa only [eval,coefficients,smul_eq_mul,mul_comm] using h

theorem private_view {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (M : Fin N → Linear q k) (J : Finset (Fin N))
    (hj : ¬ThresholdSpanSharing.accepts M J) (a z : ZMod q) :
    SigmaProtocol.StatClose (PrimeShamirTapePrivacy.view w b (coefficients ∘ M) J a)
      (PrimeShamirTapePrivacy.view w b (coefficients ∘ M) J z) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  apply PrimeShamirTapePrivacy.private_of_ideal hw
  simpa [Function.comp_def,coefficients_eval,ThresholdSpanSharing.view] using ThresholdSpanSharing.privacy M J hj a z

theorem recover_qualified {w : ℕ} (hw : 2*q≤2^w) (M : Fin N → Linear q k) (J : Finset (Fin N))
    (hj : ThresholdSpanSharing.accepts M J) {m : ℕ} (e : Fin m ≃ J) :
    ∃ c : Fin m → ZMod q, ∀ a r, (recovery w c).run (pack w (fun i => M (e i) (a,r))) =
      PMF.pure (toBits w a.val) := by
  obtain ⟨v,hv⟩ := ThresholdSpanSharing.reconstruct M J hj
  refine ⟨v ∘ e,fun a r => ?_⟩
  rw [recover hw]
  have h := e.sum_comp (fun i : J => v i*M i (a,r))
  rw [show (∑ i, (v ∘ e) i * M (e i) (a,r))=a from h.trans (hv a r)]

end Foundations.ThresholdSpanTape
