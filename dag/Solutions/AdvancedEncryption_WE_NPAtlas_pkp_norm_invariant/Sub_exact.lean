import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem solution
    {N : ℕ}
    (π : Equiv.Perm (Fin N))
    (v : Fin N → ℤ) :
    l1NormInt (permuteVec π v) = l1NormInt v := by
  unfold l1NormInt permuteVec
  exact Equiv.sum_comp π (fun i => (v i).natAbs)
