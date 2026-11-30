import Definitions.Def_Foundations_AccumulatorSignedPower

open Foundations.AccumulatorSignedPower SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing

theorem Foundations.AccumulatorSignedPower.extract (L E : ℕ) :
    (machine L E).cost ≤ bound L E ∧
    ∀ n : ℕ, ∀ [NeZero n], 1 < n → n < 2^L →
      ∀ (a b c g : (ZMod n)ˣ) (p : ℕ) (γ : ℤ),
        γ.natAbs < 2^E → p.Prime → a^p = c → b^p * c^γ = g →
        ∃ x < n, (machine L E).run
          (input L E n (b : ZMod n).val (a : ZMod n).val γ.natAbs (decide (γ < 0))) =
            PMF.pure (encodeTuple [toBits L x]) ∧ 1 < p ∧ (x : ZMod n)^p = (g : ZMod n) := by
  sorry
