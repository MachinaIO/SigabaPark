import Definitions.Def_Foundations_CyclicParity

open Foundations SigabaNeo SigabaNeo.Lattices.Algo

theorem Foundations.CyclicParity.exponent_parity :
    (∀ {G : Type} [Group G] (g : G) (a h : ℕ) (bits : List Bool), 0<h → orderOf g=2*h →
      val bits=h → (((CyclicParity.evaluate (g^a) bits).1=1 ↔ Even a) ∧
        (CyclicParity.evaluate (g^a) bits).2 ≤ 2*bits.length)) ∧
    ∃ C : ℕ, ∀ L E n h : ℕ, ∀ [NeZero n], 1<n → n<2^L → h<2^E → 0<h →
      ∀ (g : (ZMod n)ˣ), orderOf g=2*h → ∀ a : ℕ,
      (CyclicParity.testM L E).cost ≤ C*(L+E+1)^4*(4*L+6)^2 ∧
      (CyclicParity.testM L E).run (AccumulatorPower.input L E n 1 ((g^a : (ZMod n)ˣ) : ZMod n).val h) =
        PMF.pure [decide (Even a)] := by
  sorry
