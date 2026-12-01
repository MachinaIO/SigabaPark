import Definitions.Def_Foundations_SigmaStoredOrRoute

namespace Foundations.SigmaStoredOrRoute
open SigabaNeo Cslib IDHostCircuit SigmaProtocol ShamirRoot
open SigmaOrRawFields (domain)

theorem native_replay_request (N : ℕ) (R : Relation) (p : Params) (J : Impl sig) (y : R.Y) (t c z d w : Word)
    (fit : (pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w).length≤N) :
    (machine N J).run (pair (encodeTuple [paramsWord R p,R.encY y,t]) c z d w)=
      extract p J y t c z d w := by
  apply Foundations.SigmaStoredOrRoute.recover <;> assumption

end Foundations.SigmaStoredOrRoute
