import Definitions.Def_Foundations_CramerShoup_Bound

open SigabaNeo Foundations

theorem Foundations.CramerShoup.rejectBound (C : CramerShoup.Comp) (hv : C.P.Valid)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b])) :
    CramerShoup.RejectBound C := by sorry
