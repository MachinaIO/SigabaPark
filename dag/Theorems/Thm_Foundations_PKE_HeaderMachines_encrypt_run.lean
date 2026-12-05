import Definitions.Def_Foundations_PKEHeaderMachines

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderMachines Turing
open Foundations.PKE.AuthenticatedHeader (pack)
open scoped ENNReal

theorem Foundations.PKE.HeaderMachines.encrypt_run (p : Params) (N : ℕ) (I : Impl sig) (k d m : W)
    (hp : (paramsWord p).length≤N) (hk : k.length≤N) (hd : d.length≤N) (hm : m.length≤N) :
    (encrypt N I).run (encodeTuple [paramsWord p,k,d,m]) = enc p I k (pack d m) := by
  sorry
