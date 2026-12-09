import Definitions.Def_Foundations_ThresholdPublicTrace

open Foundations SigabaNeo Cslib Cslib.Probability.PMF ThresholdSigVariants Foundations.ThresholdPublicTrace
open scoped ENNReal

theorem Foundations.ThresholdPublicTrace.ordinary_coin_hidden (J K : Finset ℕ) (sign : PMF Word) (read : Word → PMF (Option (Finset ℕ))) :
    probe J K (fun _ => sign) read=uniformOfFintype Bool := by
  sorry
