import Definitions.Def_Foundations_AKEROMTargetConfirm

open Foundations
open SigabaNeo Cslib AKEPartner AKEConfirmation AKEROMTargetHost
open AKEROMTargetConfirm

theorem solution (p : ROM.Params) (x : W) (make : W → W) (A : Machine 2) (input : W) (s : History) (n : ℕ) :
    (∑' k, (uniformWord n) k * score p x (make k) k A input s) ≤ (A.time : ENNReal)*((1:ENNReal)/2^n) := by
  exact AKEROMTargetConfirm.no_query p x make A input s n
