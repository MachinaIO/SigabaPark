import Definitions.Def_Foundations_NonceRouteCost

open SigabaNeo Foundations Foundations.NonceRouteMachine Foundations.NonceRouteCheck Foundations.NonceRouteCost Classical

theorem solution :
    ∃ K : ℕ, K = 9+6*3^6*64*100 ∧ ∀ (p : AEAD.Params) (priv : Bool) (T : ℕ),
      (machine p priv T).cost ≤ K*(inputCap p T+bound p priv T+1)^2 ∧
      ∀ (used : List (List Bool)) (q : List Bool), q.length ≤ T → used.length ≤ T →
        (∀ w ∈ used, w.length = p.nonceLen) →
        (machine p priv T).run (encodeTuple [encodeTuple used,q]) =
          PMF.pure (if used.length<T ∧ allowed p priv q used then [true] else []) := by
  refine ⟨_, rfl, ?_⟩
  intro p priv T
  exact ⟨cost p priv T, NonceRouteMachine.law p priv T⟩
