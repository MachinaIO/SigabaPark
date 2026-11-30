import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem Foundations.ShannonSecrecy.additive_pad (G : Type) [AddGroup G] [Fintype G] :
    (∀ k m : G, -k + (k + m) = m) ∧ Perfect (encryptLaw (fun k m : G => k + m)) := by
  sorry
