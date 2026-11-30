import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem Foundations.ShannonSecrecy.key_fibers {K M C : Type} [Fintype K] [Nonempty K] [Nonempty M] (E : K → M → C) :
    ((∀ m n c, encryptLaw E m c = encryptLaw E n c) ↔ Perfect (encryptLaw E)) ∧
    (Perfect (encryptLaw E) ↔ ∀ c, ∃ N : ℕ, ∀ m, (fiber E m c).card = N) := by
  sorry
