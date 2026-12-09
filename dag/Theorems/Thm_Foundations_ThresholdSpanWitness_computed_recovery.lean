import Definitions.Def_Foundations_ThresholdSpanWitness

open Foundations Foundations.ThresholdSpanWitness
open ThresholdSpanEliminate ThresholdSpanTape ThresholdSpanSharing
open PrimeShamirWords SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {q k m N : ℕ} [Fact q.Prime]

/-- Elimination computes coefficients from a qualified coalition matrix and the recovery tape using those coefficients recovers every shared secret. -/
theorem Foundations.ThresholdSpanWitness.computed_recovery (M : Fin N → Linear q k) (J : Finset (Fin N)) (e : Fin m ≃ J) (hj : accepts M J)
    (w : ℕ) (hw : 2*q≤2^w) :
    ∃ c,solve (reconstruction (fun i => coefficients (M (e i))))=some c ∧
      ∀ a r,(recovery w c).run (pack w (fun i => M (e i) (a,r)))=PMF.pure (toBits w a.val) := by
  sorry
