import Definitions.Def_Foundations_CyclicParityPair

open Foundations SigabaNeo

theorem solution (L E : ℕ) :
    (CyclicParityPair.both L E).cost ≤ CyclicParityPair.bound L E ∧
    ∀ n h : ℕ, ∀ [NeZero n], 1<n → n<2^L → h<2^E →
      ∀ (g : (ZMod n)ˣ) (a b : ℕ), 0<h → orderOf g=2*h →
      (CyclicParityPair.both L E).run (CyclicParityPair.packet L E n h (g^a) (g^b)) =
        PMF.pure [decide (Even ((a*b)%(2*h)))] := by
  exact ⟨CyclicParityPair.cost ..,fun n h _ hn hw he g a b pos ord =>
    CyclicParityPair.law L E n h hn hw he g a b pos ord⟩
