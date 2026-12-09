import Definitions.Def_Foundations_CoinLogPTM
import Definitions.Def_Foundations_SchnorrID_TwoPass

open SigabaNeo Foundations Cslib Turing

theorem Foundations.SchnorrID.twoPassClosed_exists :
    ∃ K e : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig), P.Valid →
      2 ^ ℓ ≤ P.q → SchnorrID.LawsC P p ℓ t impl → ∀ A : Machine 3,
        ∃ (k n : ℕ) (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) (F : Machine),
          (Machine.ofPTM N T).cost * F.cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
          ∀ α, α < P.q → ∀ w, SchnorrID.twoPassOutC P p impl A α (some w) ≤
            ((CoinLog.twoPassC N stop T (N.initialConfig (P.elt α))).bind fun cc =>
              F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output])) w := by
  sorry
