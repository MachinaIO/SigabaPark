import Definitions.Def_Foundations_SaltedReducerGame

open Foundations Foundations.SaltedReducerGame SigabaNeo Cslib
open Foundations.SaltedSignatureTape (W)
open Foundations.SaltedSigningRelay (oracle)

theorem Foundations.SaltedReducerGame.reducer_host_game (p : Signature.Params) (s : Impl Signature.sig) (sk : W) (mode : Bool)
    (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (hk : k≤b) (ht : H.time≤b)
    (input : W) (log : List (W × W)) :
    (reducer mode b k H lens A (s.machine Signature.Alg.sign).time).runWith (Signature.signOracle p s none sk) input log =
    (A.runWith (oracle p s sk mode k H lens) input log).bind fun z =>
      ((SaltedForgeryTape.extract mode b H).run z.1).map fun w => (w,z.2) := by
  sorry
