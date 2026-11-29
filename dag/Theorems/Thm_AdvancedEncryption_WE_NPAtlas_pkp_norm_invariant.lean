import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant
    {N : ℕ}
    (π : Equiv.Perm (Fin N))
    (v : Fin N → ℤ) :
    l1NormInt (permuteVec π v) = l1NormInt v := by sorry
