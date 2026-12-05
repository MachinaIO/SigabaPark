import Definitions.Def_Foundations_OneAssociatedChoice

open Foundations SigabaNeo Cslib
open Foundations.OneAssociatedGame (W)
open Foundations.OneAssociatedChoice

theorem Foundations.OneAssociatedChoice.local_cost (B : ℕ) (right : Bool) (p : Cipher.Params) (E : Impl Cipher.sig) (ke : W) :
    (core B right p E ke).cost ≤ overhead B (E.machine Cipher.Alg.enc).cost := by
  sorry
