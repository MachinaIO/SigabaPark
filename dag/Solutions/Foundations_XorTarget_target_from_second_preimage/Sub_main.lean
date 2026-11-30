import Definitions.Def_Foundations_XorTarget_Game
import Definitions.Def_Foundations_HashGameAverage

open Foundations Foundations.XorTarget SigabaNeo
open scoped ENNReal

theorem solution {T : Type} [DecidableEq T] (n b : ℕ) (hn : n ≤ b)
    (H : Word → T) (evalH : Machine) (enc : T ↪ Word)
    (heval : ∀ x : Word, x.length = n → evalH.run x = PMF.pure (enc (H x)))
    (ε : ℝ≥0∞) (a : ℕ)
    (hard : ∀ B : Machine, B.cost ≤ finderCost b a → preimageGame n H B true ≤ ε)
    (first : PMF (Word × Machine))
    (valid : ∀ z ∈ first.support, z.1.length = n ∧ z.2.time ≤ b ∧ z.2.cost ≤ a) :
    (evaluator b evalH).cost ≤ evalCost b evalH.cost ∧
    (∀ x k : Word, x.length = n → k.length = n →
      (evaluator b evalH).run (encodeTuple [x,k]) = PMF.pure (enc (H (OTP.xorWord x k)))) ∧
    (first.bind fun z => targetGame n H z.1 z.2) true ≤ ε := by
  refine ⟨eval_cost _ _,?_,?_⟩
  · intro x k hx hk
    rw [eval_run _ _ _ _ (hx.le.trans hn) (hk.le.trans hn)]
    exact heval _ (by simpa)
  · apply HashGameAverage.mass_le
    rintro ⟨m,A⟩ hz
    obtain ⟨hm,ht,hc⟩ := valid _ hz
    rw [reduction _ _ _ _ _ hm hn ht]
    apply hard
    apply (finder_cost _ _ _).trans
    unfold finderCost LinearSigma.Generic.charge
    dsimp only
    gcongr
