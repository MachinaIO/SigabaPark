import Definitions.Def_Foundations_SchnorrGeneratedKey

open Foundations
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
open Foundations.SchnorrGeneratedKey

/-- A bounded key generator incurs its pointwise domination factor in the one-way game. -/
theorem Foundations.SchnorrGeneratedKey.uniform_challenge (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid) (B : Machine) :
    (IDPublicWitness.oneWay (rel P) d (I P p d t) (decode P hv) B true).toReal≤
      (1+(P.q:ℝ)/2^t)*(DLog.dl.problem P).gain B := by
  sorry
