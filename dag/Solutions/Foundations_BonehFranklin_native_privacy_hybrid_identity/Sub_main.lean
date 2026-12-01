import Definitions.Def_Foundations_BonehFranklinNativeGap

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.NativeGap
open SigabaNeo Cslib NoChallenge IndexedSimulator
open ROM (Word)
open scoped ENNReal

theorem solution (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (H : ℕ) (b : Bool)
    (params : C.kdfParams=KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    outputsOne (privacyExp P.val p C b A) =
      (A.time+1 : ℕ)*((dh P p C A b false-dh P p C A b true)+(key P p C A H b false-key P p C A H b true))+
      cipher P p C A b :=
  Foundations.BonehFranklin.NativeGap.bit P p C A H b params messages
