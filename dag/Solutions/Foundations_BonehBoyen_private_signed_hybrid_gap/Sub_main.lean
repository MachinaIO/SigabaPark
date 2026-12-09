import Definitions.Def_Foundations_BonehBoyenHybridBudget

namespace Foundations.BonehBoyen.HybridBudget
open SigabaNeo Cslib Pairing PuncturedPoints

theorem _root_.solution (P : CP) (p : IBE.Params) (C : BonehFranklin.Components) (A : Machine 3) (H : ℕ)
    (params : C.kdfParams=BonehFranklin.KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m,IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    outputsOne (BonehFranklin.privacyExp P.val p C false A)-outputsOne (BonehFranklin.privacyExp P.val p C true A)=
      signed (A.time+1) (A.time+1) (BonehFranklin.NativeGap.dh P p C A) (BonehFranklin.NativeGap.key P p C A H)
        (BonehFranklin.NativeGap.cipher P p C A) :=
  Foundations.BonehBoyen.HybridBudget.private_gap P p C A H params messages
end Foundations.BonehBoyen.HybridBudget
