import Definitions.Def_Foundations_ThresholdBLSGroupShares

open Foundations
open Foundations.ThresholdBLSGroupShares
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib ThresholdBLSSelection ThresholdBLSBlockChoice
variable {N : ℕ} (counts : Fin N → ℕ)

theorem solution (w : ℕ) (sec : Row counts → W) (len : ∀ i,(sec i).length=w) (b : Fin N → Bool) :
    (machine counts w).run (encodeTuple [List.ofFn b,grouped counts sec])=
      PMF.pure (grouped counts (fun j => if b j.1 then sec j else [])) := by
  apply Foundations.ThresholdBLSGroupShares.run <;> assumption
