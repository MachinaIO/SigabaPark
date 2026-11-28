import Mathlib
import Definitions.Def_WE_GapSVPTrapdoor

open scoped Matrix
open AdvancedEncryption.WE.GapSVPTrapdoor

theorem AdvancedEncryption.WE.GapSVPTrapdoor.honest_cancel
    {q k m d n : ℕ}
    (S_aug : Matrix (Fin d) (Fin k) (ZMod q))
    (S0 : Matrix (Fin 1) (Fin k) (ZMod q))
    (A : Matrix (Fin k) (Fin m) (ZMod q))
    (G : Matrix (Fin k) (Fin m) (ZMod q))
    (B : Matrix (Fin d) (Fin d) (ZMod q))
    (E : Matrix (Fin d) (Fin m) (ZMod q))
    (U : Matrix (Fin k) (Fin n) (ZMod q))
    (E' : Matrix (Fin 1) (Fin n) (ZMod q))
    (mu : Matrix (Fin 1) (Fin n) (ZMod q))
    (V : Matrix (Fin d) (Fin 1) (ZMod q))
    (R : Matrix (Fin m) (Fin m) (ZMod q))
    (GinvU : Matrix (Fin m) (Fin n) (ZMod q))
    (hAR : A * R = G)
    (hGU : G * GinvU = U)
    (hVS : Vᵀ * S_aug = S0) :
    decResidual V R GinvU (ct1 S_aug A B E) (ct2 S0 U E' mu) =
      mu + E' - (B * V)ᵀ * E * R * GinvU := by
  sorry
