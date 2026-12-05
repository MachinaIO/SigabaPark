import Definitions.Def_Foundations_PrimeShamirCoins

open Foundations.PrimeShamirCoins Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF

theorem Foundations.PrimeShamirCoins.bounded_coin_privacy_uniform :
    ∃ C : ℕ, ∀ {q N : ℕ} [Fact q.Prime] (p : Shamir.Params (ZMod q) (Fin N)) (s : ℕ),
      (seed q p.threshold s).cost ≤ C*(width q p.threshold s+1)^4 ∧
      ∀ J : Finset (Fin N), ¬Shamir.authorized p J → ∀ a b : ZMod q,
        dist (view p s J a) (view p s J b) ≤ 1/(2:ℝ)^s := by
  sorry
