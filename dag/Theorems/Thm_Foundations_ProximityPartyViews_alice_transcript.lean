import Definitions.Def_Foundations_ProximityPartyViews

open Foundations SigabaNeo Cslib Foundations.ProximityPartyViews Cslib.Probability.PMF

theorem Foundations.ProximityPartyViews.alice_transcript {K : Type} (P t : ℕ) [Fact P.Prime] (keys : PMF K)
    (cnt : Fin t → ℕ) (derive : K → Masks P t) (a b d : Fin t → ZMod P)
    (h : ∀ i, a i = b i ↔ a i = d i) :
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a b k)) =
    (keys.bind fun k => (uniformOfFintype (Fin t → ZMod P)).map (aliceView cnt derive a d k)) := by
  sorry
