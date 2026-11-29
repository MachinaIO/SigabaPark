import Definitions.Def_WE_NTRU_LOHE

open AdvancedEncryption.WE.NTRULOHE

/-- Exact algebraic collapse of a single Zero-Free NTRU-LOHE ciphertext under the public
zero-test key `p_zt = h * f`: if `f * fInv = 1`, then
`p_zt * c = x * (h * z) + h * g`, an exact worst-case Ring-LWE sample with effective secret
`Z' = h * z` and correlated noise `e' = h * g` sharing the common secret factor `h`. -/
theorem AdvancedEncryption.WE.NTRU_LOHE.ntru_single_ct_collapse
    (R : Type*) [CommRing R] (f fInv h z g x : R)
    (hf : f * fInv = 1) :
    ntruZeroTest (ntruZeroTestKey h f) (ntruEnc fInv z g x) =
    x * (h * z) + h * g := by
  sorry
