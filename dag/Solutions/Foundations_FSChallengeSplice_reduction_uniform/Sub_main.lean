import Definitions.Def_Foundations_FSChallengeSplice

open Foundations
open Cslib SigabaNeo ROM Cslib.Probability
open Foundations.FSChallengeSplice

theorem solution  {ℓ r : ℕ} (j : Fin r) (a b : Fin r → BitString ℓ) :
    (FSIndexedSplice.machine r ℓ (r*ℓ)).run (encodeTuple [List.replicate j.val false,pack a,pack b])=
      PMF.pure (pack (Forking.splice j a b)) := by
  apply FSChallengeSplice.run <;> assumption
