import Definitions.Def_Foundations_SigmaActiveWholeWI

open Classical
open Foundations
open SigabaNeo Cslib SigmaProtocol SigmaActiveFiveGame SigmaActivePhase SigmaActiveTick
open Foundations.SigmaActiveWholeWI

/-- The private key is used only before begin. The saved configuration then resumes with the public verifier, with its original unused source bits. -/
theorem Foundations.SigmaActiveWholeWI.original_win_independence {R : Relation} (p : Params) (J : Impl sig) (hv : SpecialHVZK R p J)
    (d : ID.Params) (I : Impl ID.sig) (vk l r : W) (x x' : R.X) (y : R.Y)
    (law : SigmaActiveRetirement.Laws d I l R p J x y)
    (law' : SigmaActiveRetirement.Laws d I r R p J x' y)
    (valid : R.rel x y) (valid' : R.rel x' y) (A : Machine 5) :
    SigmaOrPublicForkEvent.activeWin d I vk l A = SigmaOrPublicForkEvent.activeWin d I vk r A := by
  sorry
