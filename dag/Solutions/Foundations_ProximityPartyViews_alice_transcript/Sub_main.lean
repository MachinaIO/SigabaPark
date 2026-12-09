import Definitions.Def_Foundations_ProximityPartyViews

open Foundations SigabaNeo Cslib Foundations.ProximityPartyViews Cslib.Probability.PMF

theorem solution {K : Type} (P t : ℕ) [Fact P.Prime] (keys : PMF K)
    (cnt : Fin t → ℕ) (derive : K → Masks P t) (a b d : Fin t → ZMod P)
    (h : ∀ i, a i = b i ↔ a i = d i) :
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a b k)) =
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a d k)) := by
  exact ProximityPartyViews.key_visible P t keys cnt derive a b d h
