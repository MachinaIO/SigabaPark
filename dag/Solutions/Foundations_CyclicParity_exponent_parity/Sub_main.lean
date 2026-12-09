import Definitions.Def_Foundations_CyclicParity

open Foundations SigabaNeo SigabaNeo.Lattices.Algo

theorem solution :
    (∀ {G : Type} [Group G] (g : G) (a h : ℕ) (bits : List Bool), 0<h → orderOf g=2*h →
      val bits=h → (((CyclicParity.evaluate (g^a) bits).1=1 ↔ Even a) ∧
        (CyclicParity.evaluate (g^a) bits).2 ≤ 2*bits.length)) ∧
    ∃ C : ℕ, ∀ L E n h : ℕ, ∀ [NeZero n], 1<n → n<2^L → h<2^E → 0<h →
      ∀ (g : (ZMod n)ˣ), orderOf g=2*h → ∀ a : ℕ,
      (CyclicParity.testM L E).cost ≤ C*(L+E+1)^4*(4*L+6)^2 ∧
      (CyclicParity.testM L E).run (AccumulatorPower.input L E n 1 ((g^a : (ZMod n)ˣ) : ZMod n).val h) =
        PMF.pure [decide (Even a)] := by
  constructor
  · intro G _ g a h bits pos ord hv
    rw [(CyclicParity.evaluate_spec (g^a) bits).1,hv]
    exact ⟨CyclicParity.parity_iff g a h pos ord,(CyclicParity.evaluate_spec ..).2⟩
  · refine ⟨CyclicParity.factor,?_⟩
    intro L E n h _ hn hw he pos g ord a
    exact ⟨CyclicParity.test_cost ..,by simp only [CyclicParity.test_law L E n h hn hw he,CyclicParity.parity_iff g a h pos ord]⟩
