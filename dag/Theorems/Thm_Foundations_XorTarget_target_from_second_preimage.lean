import Definitions.Def_Foundations_XorTarget_Game
import Definitions.Def_Foundations_HashGameAverage

open Foundations Foundations.XorTarget SigabaNeo
open scoped ENNReal

theorem Foundations.XorTarget.target_from_second_preimage {T : Type} [DecidableEq T] (n b : ℕ) (hn : n ≤ b)
    (H : Word → T) (evalH : Machine) (enc : T ↪ Word)
    (heval : ∀ x : Word, x.length = n → evalH.run x = PMF.pure (enc (H x)))
    (ε : ℝ≥0∞) (a : ℕ)
    (hard : ∀ B : Machine, B.cost ≤ finderCost b a → preimageGame n H B true ≤ ε)
    (first : PMF (Word × Machine))
    (valid : ∀ z ∈ first.support, z.1.length = n ∧ z.2.time ≤ b ∧ z.2.cost ≤ a) :
    (evaluator b evalH).cost ≤ evalCost b evalH.cost ∧
    (∀ x k : Word, x.length = n → k.length = n →
      (evaluator b evalH).run (encodeTuple [x,k]) = PMF.pure (enc (H (OTP.xorWord x k)))) ∧
    (first.bind fun z => targetGame n H z.1 z.2) true ≤ ε := by sorry
