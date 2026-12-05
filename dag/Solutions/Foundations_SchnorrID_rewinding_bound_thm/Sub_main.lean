import Definitions.Def_Foundations_Impl_SchnorrID_Rewind

open SigabaNeo Foundations

theorem solution :
    ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (A : Machine 3),
      P.Valid → 2 ^ ℓ ≤ P.q → SchnorrID.Laws P p ℓ t impl →
      (∑' α, NumberKit.uniformZ P.q α * SchnorrID.winAt P p impl A α).toReal ^ 2 -
          (∑' α, NumberKit.uniformZ P.q α * SchnorrID.winAt P p impl A α).toReal / 2 ^ ℓ ≤
        (∑' α, NumberKit.uniformZ P.q α *
          SchnorrID.forkOut P p ℓ impl A α (some (Schnorr.sc P α))).toReal ∧
      prob (ID.exp p impl ID.Attack.direct A) (fun r => r.2.won = true) ≤
        (1 + (P.q : ℝ) / 2 ^ t) *
          (∑' α, NumberKit.uniformZ P.q α * SchnorrID.winAt P p impl A α).toReal :=
  fun _ _ _ _ _ A hv hcq hl =>
    ⟨SchnorrID.rewinding_bound hv hcq hl A, SchnorrID.prob_exp_le hv hl A⟩
