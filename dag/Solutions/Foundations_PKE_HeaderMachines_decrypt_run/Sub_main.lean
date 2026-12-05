import Definitions.Def_Foundations_PKEHeaderMachines

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.HeaderMachines Turing
open Foundations.PKE.AuthenticatedHeader (pack)
open scoped ENNReal

theorem solution (p src : Params) (N D : ℕ) (I : Impl sig) (k d c : W)
    (hp : (paramsWord src).length≤N) (hk : k.length≤N) (hd : d.length=D) (hD : D≤N) (hc : c.length≤N) :
    ((decrypt N D I).run (encodeTuple [paramsWord src,k,d,c])).map (fun w => encResult (decodeResult p w)) =
      AuthenticatedHeader.decrypt p src I d k c := by
  exact Foundations.PKE.HeaderMachines.decryption p src N D I k d c hp hk hd hD hc
