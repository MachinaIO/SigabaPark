import Definitions.Def_Foundations_BonehFranklinDispatchLoss

namespace Foundations.BonehFranklin.DispatchLoss
open SigabaNeo Cslib IndexedSimulator
open scoped ENNReal

theorem _root_.solution (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (H t : ℕ)
    (params : C.kdfParams=KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m,IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    |(outputsOne (privacyExp P.val p C false A)-outputsOne (privacyExp P.val p C true A))-
      BonehBoyen.HybridBudget.signed (A.time+1) (A.time+1) (trial P p C A t)
        (NativeGap.key P p C A H) (NativeGap.cipher P p C A)| ≤
      4*((A.time+1:ℕ):ℝ)*slack A.time t :=
  Foundations.BonehFranklin.DispatchLoss.native P p C A H t params messages
end Foundations.BonehFranklin.DispatchLoss
