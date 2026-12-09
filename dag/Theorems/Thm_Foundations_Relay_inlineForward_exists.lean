import Definitions.Def_Foundations_InlineRelay

open SigabaNeo Foundations Foundations.Relay

theorem Foundations.Relay.inlineForward_exists (ops ops' m Q L E wl : ℕ)
    (H : Fin ops → FwdRoutine (m + 3) ops') (hQ : ∀ o, (H o).time ≤ Q) :
    ∃ F : ℕ, ∀ (A : Machine ops) (w₀ ws : List Bool), w₀.length ≤ wl → ws.length ≤ wl →
      ∃ B : Machine ops', B.cost ≤ F * A.cost ∧
        ∀ (σ τ : Type) (O' : Fin ops' × List Bool → StateT τ PMF (List Bool))
          (Oj : Fin ops × List Bool → StateT (σ × τ) PMF (List Bool)) (enc : σ → List Bool)
          (InvS : σ → Prop),
          (∀ o b s, b.length ≤ A.time → InvS s →
            FwdRuns O' (H o) (Inline.layout b [] (enc s))
              (fun t => (Oj (o, b) (s, t)).map fun r =>
                (Inline.layout b r.1 (enc r.2.1), r.2.2))) →
          (∀ o b s t, b.length ≤ A.time → InvS s → ∀ r ∈ (Oj (o, b) (s, t)).support,
            InvS r.2.1 ∧ r.1.length ≤ L ∧ (enc r.2.1).length ≤ E) →
          ∀ s₀, InvS s₀ → enc s₀ = ws → ∀ (x : List Bool) (t : τ),
            B.runWith O' x t = (A.runWith Oj w₀ (s₀, t)).map fun r => (r.1, r.2.2) := by
  sorry
