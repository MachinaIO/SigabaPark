import Definitions.Def_Foundations_IBESelectivePrelude

open Foundations Foundations.IBESelectivePrelude
open SigabaNeo Cslib ROM ROMStatefulDriver Cascade.PacketRoute Yao.PrepWriter

theorem solution (p : IBE.Params) (impl : SigabaNeo.Impl IBE.sig) (b : Bool) (st d : ROM.Word) (L : ℕ)
    (F : Plan 3 3) (A : Machine 3) (valid : IBE.IsId p d) (fits : ∀ k∈(IBE.setup p impl).support,k.1.length≤L) :
    IBE.selExp p impl b (reducer p st d L F A) =
      ((IBE.setup p impl).bind fun k =>
        A.runWith (host F L (IBE.selOracle p impl b)) (encodeTuple [IBE.paramsWord p,k.1]) (st,selected d k)).map
        (fun r => (r.1,r.2.2)) := by
  apply IBESelectivePrelude.launch <;> assumption
