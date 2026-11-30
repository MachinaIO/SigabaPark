import Definitions.Def_Foundations_NonceRoutePlan

open SigabaNeo Foundations Foundations.NonceRoutePrivacy Foundations.NonceRoutePlan

theorem Foundations.NonceRoutePlan.privacy_request (p : AEAD.Params) (T : ℕ) :
    (pre p T).cost ≤ budget p T ∧ ∀ (used : List (List Bool)) (q : List Bool),
      q.length ≤ T → used.length ≤ T → (∀ w ∈ used,w.length=p.nonceLen) →
      (pre p T).run (encodeTuple [encodeTuple used,q]) =
        PMF.pure (encodeTuple [(plan p T used q).1,(plan p T used q).2]) := by
  sorry
