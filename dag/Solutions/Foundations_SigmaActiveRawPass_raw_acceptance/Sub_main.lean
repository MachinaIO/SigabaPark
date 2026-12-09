import Definitions.Def_Foundations_SigmaActiveRawPass

open Classical
open Foundations
open SigabaNeo Cslib SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaActiveVerdict
open Foundations.SigmaActiveRawPass

/-- The two continuations retain the first request verbatim, including an arbitrary commitment encoding. A successful pass contains a response accepted by the actual Sigma verifier on that raw commitment and challenge. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (y : R.Y)
    (A : Machine 5) (f : Check p.chalLen)
    (law : ∀ t c z,f t c z=true → Accepting p J y t (List.ofFn c) z)
    (s : Option (Saved A)) (c : Chal p.chalLen) (win : (read A f s c).ok=true) :
    Accepting p J y (read A f s c).t (List.ofFn c) (read A f s c).z := by
  exact Foundations.SigmaActiveRawPass.verified R p J y A f law s c win
