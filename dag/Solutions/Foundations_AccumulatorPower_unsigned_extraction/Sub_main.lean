import Definitions.Def_Foundations_AccumulatorPower

open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Foundations.AccumulatorPower

theorem solution (L E : ℕ) :
    (machine L E).Deterministic ∧
    (machine L E).time + (machine L E).descLen ≤
      Foundations.RSATDF.FSI.costF * (L + E + 1)^4 ∧
    ∀ n b a k p c g : ℕ, n < 2^L → b < n → a < n → k < 2^E →
      p.Prime → a^p ≡ c [MOD n] → b^p * c^k ≡ g [MOD n] →
      ∃ x < n, (machine L E).run (input L E n b a k) =
        PMF.pure (encodeTuple [toBits L x]) ∧ 1 < p ∧ x^p ≡ g [MOD n] := by
  refine ⟨Foundations.SchnorrM.deterministic_machB (shape L E) _, cost L E, ?_⟩
  intro n b a k p c g hn hb ha hk hp hmem hnon
  refine ⟨_, Nat.mod_lt _ (by omega), run_machine L E n b a k hn hb ha hk, hp.one_lt, ?_⟩
  apply Nat.ModEq.trans ((Nat.mod_modEq _ _).pow p)
  rw [mul_pow, ← pow_mul, mul_comm k p, pow_mul]
  exact ((Nat.ModEq.refl _).mul (hmem.pow k)).trans hnon
