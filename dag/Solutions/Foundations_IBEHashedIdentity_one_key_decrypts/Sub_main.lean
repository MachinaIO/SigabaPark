import Definitions.Def_Foundations_IBEHashedIdentity

open Foundations Foundations.IBEHashedIdentity
open SigabaNeo Cslib RandomOracle
open scoped ENNReal
variable {I D : Type}

theorem solution (p : IBE.Params) (impl : Impl IBE.sig) (hc : IBE.Correct p impl)
    {t n : ℕ} (encode : Fin n → W) (valid : ∀ d, IBE.IsId p (encode d))
    (h : IBEIdentityCollisions.Table t n) (i j : Fin t) (hs : IBEIdentityCollisions.select h=some (i,j))
    (keys : W × W) (hk : keys ∈ (IBE.setup p impl).support) (m : W) (hm : IBE.IsMsg p m) :
    i≠j ∧ decryptLaw p impl encode h keys i j m m=1 := by
  apply IBEHashedIdentity.selected <;> assumption
