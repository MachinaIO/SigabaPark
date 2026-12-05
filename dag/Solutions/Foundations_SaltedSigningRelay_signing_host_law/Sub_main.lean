import Definitions.Def_Foundations_SaltedSigningRelay

open Foundations Foundations.SaltedSigningRelay SigabaNeo Cslib
open Foundations.SaltedSignatureTape (W)

theorem solution (p : Signature.Params) (s : Impl Signature.sig) (sk : W) (mode : Bool)
    (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (hb : A.time≤b) (hk : k≤b) (ht : H.time≤b)
    (input : W) (log : List (W × W)) :
    (relay mode b k H lens A (s.machine Signature.Alg.sign).time).runWith (Signature.signOracle p s none sk) input log =
    A.runWith (oracle p s sk mode k H lens) input log := by
  exact Foundations.SaltedSigningRelay.hostLaw p s sk mode b k H lens A hb hk ht input log
