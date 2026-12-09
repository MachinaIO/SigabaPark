import Definitions.Def_Foundations_IBEOneKeyGame

open Foundations Foundations.IBEOneKeyGame
open SigabaNeo IBEIdentityCollisions IBEHashedIdentity
variable (p : IBE.Params) (impl : Impl IBE.sig) (encode : Fin 256 → W) (keys : W × W)

theorem solution (hc : IBE.Correct p impl) (valid : ∀ d, IBE.IsId p (encode d))
    (hk : keys ∈ (IBE.setup p impl).support) (m₀ m₁ : W)
    (hm₀ : IBE.IsMsg p m₀) (hm₁ : IBE.IsMsg p m₁) (ne : m₀≠m₁) :
    11/256 < average p impl encode keys m₀ m₁-1/2 := by
  apply IBEOneKeyGame.advantage <;> assumption
