import Definitions.Def_Foundations_RSATDF_MRBasesNZ
import Theorems.Thm_Foundations_RSATDF_mr_liars_half
import Theorems.Thm_Foundations_RSATDF_mr_bases_nz_of_liars_half
import Theorems.Thm_Foundations_RSATDF_primality_prog_of_bases_nz

open SigabaNeo Foundations

theorem solution :
    RSATDF.PrimalityProg :=
  Foundations.RSATDF.primality_prog_of_bases_nz
    (Foundations.RSATDF.mr_bases_nz_of_liars_half Foundations.RSATDF.mr_liars_half)
