import Definitions.Def_Foundations_SigmaActiveRawFork

open Classical
open Foundations
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume SigmaActiveVerdict
open SigmaActiveRawPass (read)
open Foundations.SigmaActiveRawFork

/-- The two fresh challenge tapes share the private probing history and all remaining source coins. The actual extractor receives the two raw responses. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (A : Machine 5) (check : R.Y → Check p.chalLen) (D : PMF (Seed R.Y A))
    (valid : ∀ y t c z,check y t c z=true → Accepting p J y t (List.ofFn c) z) :
    let ε := (once A check D true).toReal
    ε^2-ε/2^p.chalLen ≤ ((results R p J A check D).map (fun k => decide (R.IsWitWord k.2 k.1)) true).toReal := by
  exact Foundations.SigmaActiveRawFork.sound R p J ss A check D valid
