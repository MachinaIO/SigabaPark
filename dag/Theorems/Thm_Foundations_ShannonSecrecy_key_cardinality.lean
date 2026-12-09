import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem Foundations.ShannonSecrecy.key_cardinality {K M C : Type} [Fintype K] [Nonempty K] [Fintype M] [Nonempty M]
    (E : K → M → C) (D : K → C → M) (hc : ∀ k m, D k (E k m) = m)
    (hs : Perfect (encryptLaw E)) : Fintype.card M ≤ Fintype.card K := by
  sorry
