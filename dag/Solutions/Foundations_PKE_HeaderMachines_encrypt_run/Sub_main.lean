import Definitions.Def_Foundations_PKEHeaderMachines

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderMachines Turing
open Foundations.PKE.AuthenticatedHeader (pack)
open scoped ENNReal

theorem solution (p : Params) (N : ℕ) (I : Impl sig) (k d m : W)
    (hp : (paramsWord p).length≤N) (hk : k.length≤N) (hd : d.length≤N) (hm : m.length≤N) :
    (encrypt N I).run (encodeTuple [paramsWord p,k,d,m]) = enc p I k (pack d m) := by
  exact Foundations.PKE.HeaderMachines.encryption p N I k d m hp hk hd hm
