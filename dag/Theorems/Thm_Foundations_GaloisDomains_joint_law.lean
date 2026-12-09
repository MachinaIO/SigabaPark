import Definitions.Def_Foundations_GaloisDomains

open Foundations Foundations.GaloisDomains Foundations.GaloisCounter Cslib.Probability.PMF

theorem Foundations.GaloisDomains.joint_law {F : Type} [Field F] [Fintype F] {Q : ℕ} (N : Fin Q ↪ Nonce)
    (b : Fin Q → ℕ) (hb : ∀ i, b i ≤ 2^32-2) :
    (uniformOfFintype (Addr → F)).map (fun f => f ∘ schedule N b hb) =
      uniformOfFintype (Slots b → F) := by
  sorry
