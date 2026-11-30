import Definitions.Def_Foundations_CramerShoup_Reject

open SigabaNeo Foundations

theorem solution (C : CramerShoup.Comp) (hv : C.P.Valid)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b])) :
    CramerShoup.RejectBound C :=
  CramerShoup.rejectBound_holds C hv hdig hWD hM
