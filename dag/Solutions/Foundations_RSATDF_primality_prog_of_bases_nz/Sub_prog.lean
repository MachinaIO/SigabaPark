import Definitions.Def_Foundations_RSATDF_MRProg

open SigabaNeo Foundations

theorem solution :
    RSATDF.MRBasesNZExist → RSATDF.PrimalityProg :=
  Foundations.RSATDF.MRProg.primalityProg_of_basesNZ
