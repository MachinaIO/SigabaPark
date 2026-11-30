import Definitions.Def_Foundations_SaltedTwoMachineCost

open Foundations Foundations.SaltedTwoMachineCost SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedNativeBridge (signer)
open Foundations.SaltedKeyGame (publicWord verdict)
open Foundations.MerkleSlotExtraction (test)

theorem Foundations.SaltedTwoMachineCost.enhanced_costed_security : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : p.digestLen∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : ∀ k∈(Signature.keyGen b s).support, ∀ z∈(A.runWith (honest p (fun r m => signer b s k.2 (NativeSaltedSignature.digest p h r m))) (publicWord b k.1) []).support, z.2.length≤Q),
    ∃ k∈(Signature.keyGen b s).support, ∃ j : Fin Q,
      (EnhancedSaltNative.reducer p h s A).cost≤c*(size p h b s A Q+1)^e ∧
      (EnhancedSaltReduction.attack p h b s k A Q j.val).cost≤c*(size p h b s A Q+1)^e ∧
      let H := NativeSaltedSignature.digest p h
      let real := (Signature.keyGen b s).bind fun z =>
        (A.runWith (honest p (fun r m => signer b s z.2 (H r m))) (publicWord b z.1) []).map
          (test (EnhancedSaltRaw.valid p H (verdict b s z.1)))
      real true ≤ ((Signature.forgeExp b s none (EnhancedSaltNative.reducer p h s A)).map (test (Signature.Wins b))) true +
        (Q:ENNReal)*(EnhancedSaltReduction.exp p h (EnhancedSaltReduction.attack p h b s k A Q j.val)) true := by
  sorry
