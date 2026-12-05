import Definitions.Def_Foundations_ThresholdPublicTrace

open Foundations SigabaNeo Cslib Cslib.Probability.PMF ThresholdSigVariants Foundations.ThresholdPublicTrace
open scoped ENNReal

theorem solution (J K : Finset ℕ) (sign : PMF Word) (read : Word → PMF (Option (Finset ℕ))) :
    probe J K (fun _ => sign) read=uniformOfFintype Bool := by
  exact Foundations.ThresholdPublicTrace.ordinary J K sign read
