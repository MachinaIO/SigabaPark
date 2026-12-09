import Definitions.Def_Foundations_SchnorrGeneratedViews

open Foundations
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SigmaVariableRelay
open Foundations.SchnorrGeneratedViews

/-- The two native protocols use the same encoded group statement. On arbitrary commitments the bounded verifier uses cutW. Only the analytic decoding of a public key uses the inverse of an injective encoding. -/
theorem Foundations.SchnorrGeneratedViews.generated_verifier (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (a : ℕ) : IDDirectBridge.Laws d (I P p d t) p.chalLen (vkOf P a) (cutW P)
      (Accepting p (J P p t) (decode P hv (vkOf P a))) := by
  sorry
