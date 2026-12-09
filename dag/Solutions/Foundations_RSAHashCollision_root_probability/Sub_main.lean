import Definitions.Def_Foundations_Impl_RSAHashCollision

open Foundations

theorem solution {N e : ℕ} [NeZero N] (he : e.Prime)
    (hc : (Nat.card (ZMod N)ˣ).Coprime e)
    (μ : PMF ((ZMod N)ˣ × ((ZMod N)ˣ × Fin e) × ((ZMod N)ˣ × Fin e))) :
    prob μ (fun z => z.2.1 ≠ z.2.2 ∧ RSAHashCollision.hash e z.1 z.2.1 = RSAHashCollision.hash e z.1 z.2.2) ≤
    prob μ (fun z => (RSAHashCollision.fromCollision e z.1 z.2.1 z.2.2)^e=z.1) := by
  exact RSAHashCollision.collision_le_inversion he hc μ
