import Definitions.Def_Foundations_BLSAggregateUnmask

open SigabaNeo Foundations Foundations.ROM Foundations.BLSAggregateUnmask

theorem solution (P : Pairing.Certified.Params) (d sig known a b : ℕ) (hd : 0<d) (hlt : d<P.val.q)
    (h : (sig : ZMod P.val.q) = d*(a*b)+known) :
    recover P d (P.val.g1 sig) (P.val.g1 known) = PMF.pure (P.val.g1 (a*b%P.val.q)) := by
  exact BLSAggregateUnmask.recovered P d sig known a b hd hlt h
