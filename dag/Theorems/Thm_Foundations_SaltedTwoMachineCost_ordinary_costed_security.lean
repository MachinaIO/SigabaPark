import Definitions.Def_Foundations_SaltedTwoMachineCost

open Foundations Foundations.SaltedTwoMachineCost SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedNativeBridge (signer)
open Foundations.SaltedKeyGame (publicWord verdict)
open Foundations.MerkleSlotExtraction (test)

theorem Foundations.SaltedTwoMachineCost.ordinary_costed_security : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : 2*p.keyLen+2*p.digestLen+2∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : A.time≤Q),
    ∃ k∈(Signature.keyGen b s).support, ∃ j : Fin Q,
      (SaltedNativeSecurity.reducer p h s A).cost≤c*(size p h b s A Q+1)^e ∧
      (SaltCollisionReduction.attack p h b s k A Q j.val).cost≤c*(size p h b s A Q+1)^e ∧
      let H := NativeSaltedSignature.digest p h
      let real := (Signature.keyGen b s).bind fun z =>
        (A.runWith (honest p (fun r m => signer b s z.2 (RandomizedDigestSign.input H r m))) (publicWord b z.1) []).map
          (test (SaltedRawSecurity.valid p H (verdict b s z.1)))
      real true ≤ ((Signature.forgeExp b s none (SaltedNativeSecurity.reducer p h s A)).map (test (Signature.Wins b))) true +
        (Q:ENNReal)*(TCRHash.tcrExp p h (SaltCollisionReduction.attack p h b s k A Q j.val)) true := by
  sorry
