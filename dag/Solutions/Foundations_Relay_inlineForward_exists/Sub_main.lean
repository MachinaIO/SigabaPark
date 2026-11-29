import Definitions.Def_Foundations_InlineForward

open SigabaNeo Foundations Foundations.Relay

namespace Foundations.Relay.InlineForwardSolution

open Foundations.InlineFwd

theorem fixFactor_mono {l l' : ℕ} (h : l ≤ l') : fixFactor l ≤ fixFactor l' := by
  unfold fixFactor
  have := Nat.size_le_size (show l + 2 ≤ l' + 2 by omega)
  gcongr

end Foundations.Relay.InlineForwardSolution

open Foundations.InlineFwd Foundations.Relay.InlineForwardSolution in
theorem solution (ops ops' m Q L E wl : ℕ)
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
  refine ⟨fwdFactor0 H Q L wl * wsFactor wl * fixFactor wl, fun A w₀ ws hw₀ hws => ?_⟩
  refine ⟨fwdMachine H (A.fixInput w₀) ws Q L, ?_, ?_⟩
  · have h1 := cost_fwdMachine_le H (A.fixInput w₀) ws Q L
    have h2 := A.cost_fixInput_le w₀
    have h3 := fwdFactor0_mono H Q L hws
    have h4 := wsFactor_mono hws
    have h5 := fixFactor_mono hw₀
    calc (fwdMachine H (A.fixInput w₀) ws Q L).cost
        ≤ (fwdFactor0 H Q L ws.length * wsFactor ws.length) * (A.fixInput w₀).cost := h1
      _ ≤ (fwdFactor0 H Q L wl * wsFactor wl) * (fixFactor wl * A.cost) := by
          gcongr
          exact h2.trans (Nat.mul_le_mul_right _ h5)
      _ = _ := by ring
  · intro σ τ O' Oj enc InvS hH hInv s₀ hs₀ henc x t
    rw [runWith_fwdMachine H (A.fixInput w₀) ws Q L O' enc InvS Oj hQ hH
      (fun o b s t hb hs r hr => ⟨(hInv o b s t hb hs r hr).1, (hInv o b s t hb hs r hr).2.1⟩)
      s₀ hs₀ henc x t, Machine.runWith_fixInput]
