import Definitions.Def_Foundations_AccumulatorPower

open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Foundations.AccumulatorPower

theorem Foundations.AccumulatorPower.unsigned_extraction (L E : ℕ) :
    (machine L E).Deterministic ∧
    (machine L E).time + (machine L E).descLen ≤
      Foundations.RSATDF.FSI.costF * (L + E + 1)^4 ∧
    ∀ n b a k p c g : ℕ, n < 2^L → b < n → a < n → k < 2^E →
      p.Prime → a^p ≡ c [MOD n] → b^p * c^k ≡ g [MOD n] →
      ∃ x < n, (machine L E).run (input L E n b a k) =
        PMF.pure (encodeTuple [toBits L x]) ∧ 1 < p ∧ x^p ≡ g [MOD n] := by
  sorry
