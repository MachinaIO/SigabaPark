import Definitions.Def_Foundations_NoncePadPairJournal

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib
open Foundations.NoncePadPairJournal

theorem solution (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (g : W → W → W)
    (hs : ∀ m v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.sign p I k m v=PMF.pure (g m v))
    (hv : ∀ m t v,NonceMAC.IsMsg p m → NonceMAC.IsNonce p v → NonceMAC.accepts p I k m t v=PMF.pure (decide (g m v=t)))
    (A : Machine 1) :
    ((machine p A).runWith (host p g) [] []).map (fun z => MAC.Accepts z.1)=
      (A.runWith (NonceMAC.signOracle p I k) (NonceMAC.paramsWord p) []).bind
        (fun z => NonceMAC.forgeryWins p I k z.2 z.1) := by
  exact Foundations.NoncePadPairJournal.game p I k g hs hv A
