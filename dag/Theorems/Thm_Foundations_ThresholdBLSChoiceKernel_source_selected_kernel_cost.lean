import Definitions.Def_Foundations_ThresholdBLSChoiceKernel

open Foundations Foundations.ThresholdBLSChoiceKernel
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSSource ThresholdBLSLinear
open ThresholdBLSSelection ThresholdSpanTape ThresholdBLSStackTape ThresholdBLSStackProgram
open MerkleBounds ThresholdBLSBudgetRules

theorem Foundations.ThresholdBLSChoiceKernel.source_selected_kernel_cost : ∃ C e : ℕ,∀ (i : Inputs) (B : ℕ),(ThresholdBLSChoiceKernel.machine i B).bound≤C*(ThresholdBLSChoiceKernel.size i+B+1)^e := by
  sorry
