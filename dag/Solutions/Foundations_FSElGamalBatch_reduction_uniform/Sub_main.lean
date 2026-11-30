import Definitions.Def_Foundations_FSElGamalBatch

open Foundations SigabaNeo Cslib
open Foundations.DLog Foundations.FSElGamalBatch
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ)
    (hc : 2^p.chalLen ≤ P.q) (secret : ℕ) (fs : List (Fork P))
    (valid : ∀ f ∈ fs, Valid P p coins f) :
    batch P p coins (Schnorr.gen P ^ secret) fs = PMF.pure (fs.map (decrypt P secret)) := by
  exact FSElGamalBatch.correct P hv p coins hc secret fs valid
