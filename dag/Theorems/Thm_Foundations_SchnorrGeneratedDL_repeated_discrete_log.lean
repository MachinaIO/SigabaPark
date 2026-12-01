import Definitions.Def_Foundations_SchnorrGeneratedDL

open Foundations
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
open Foundations.SchnorrGeneratedDL

/-- The inverter is run on the actual uniform discrete-log problem. The bounded exponent sampler costs q/2^t per transcript and at most the factor 1+q/2^t on the generated public-key distribution. -/
theorem Foundations.SchnorrGeneratedDL.repeated_discrete_log (r : ℕ) (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 4) :
    let ε := ((IDRepeatedHost.real r d (I P p d t) A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
    ∃ u : ℝ,0≤u ∧ u≤1 ∧ ε≤u+A.time*((P.q:ℝ)/2^t) ∧
      u^2/r-u/2^p.chalLen≤(1+(P.q:ℝ)/2^t)*(DLog.dl.problem P).gain (machine r P p d t A) := by
  sorry
