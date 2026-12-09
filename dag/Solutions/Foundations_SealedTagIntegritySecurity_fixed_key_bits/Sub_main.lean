import Definitions.Def_Foundations_SealedTagIntegritySecurity

open Foundations
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature
open SealedTagCounterRows (wide)
open SealedTagTableSecurity (average)
open Foundations.SealedTagIntegritySecurity

theorem solution (s b v d L m t : ℕ) (J : Impl PRF.sig) (hf : PRF.WellFormed (SealedTagSwitch.params s b (v+d) m) J)
    (secure : PRF.Secure (SealedTagSwitch.params s b (v+d) m) J) (p : MAC.Params) (I : Impl MAC.sig) (k : W)
    (hl : L≤2^d) (A : Machine 1) (x : W) :
    let game := fun D : PMF (PRF.Funs (v+d) m) => (SealedTagTableSecurity.experiment p I k v (L*m) t A x (D.map (wide v d L m hl)) true).toReal
    IndistBits s (cost p I k v d L m t hl A x) (game (SealedTagSwitch.keyed s b (v+d) m J)) (game (uniformOfFintype _)) := by
  exact SealedTagIntegritySecurity.bits s b v d L m t J hf secure p I k hl A x
