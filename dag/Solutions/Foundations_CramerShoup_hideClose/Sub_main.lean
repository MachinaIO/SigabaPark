import Definitions.Def_Foundations_CramerShoup_Hide

open SigabaNeo Foundations

theorem solution (C : CramerShoup.Comp) (hv : C.P.Valid) :
    CramerShoup.HideClose C :=
  CramerShoup.hideClose_holds C hv
