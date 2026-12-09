import Definitions.Def_Foundations_EnhancedSaltReduction

open Foundations Foundations.EnhancedSaltReduction SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedNativeBridge (signer)
open Foundations.SaltedKeyGame (publicWord verdict)
open Foundations.EnhancedSaltRaw (valid)
open Foundations.MerkleSlotExtraction (test)

theorem solution (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : p.digestLen∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : ∀ k∈(Signature.keyGen b s).support, ∀ z∈(A.runWith (honest p (fun r m => signer b s k.2 (NativeSaltedSignature.digest p h r m))) (publicWord b k.1) []).support, z.2.length≤Q) :
    ∃ k∈(Signature.keyGen b s).support, ∃ j : Fin Q,
      let H := NativeSaltedSignature.digest p h
      let real := (Signature.keyGen b s).bind fun z =>
        (A.runWith (honest p (fun r m => signer b s z.2 (H r m))) (publicWord b z.1) []).map
          (test (valid p H (verdict b s z.1)))
      real true ≤ ((Signature.forgeExp b s none (EnhancedSaltNative.reducer p h s A)).map (test (Signature.Wins b))) true +
        (Q:ENNReal)*(exp p h (attack p h b s k A Q j.val)) true := by
  exact Foundations.EnhancedSaltReduction.security p h b s hw hm A Q hq
