import Definitions.Def_Foundations_SaltedAttackCost
import Definitions.Def_Foundations_EnhancedSaltReduction
import Definitions.Def_Foundations_EnhancedSaltCost

/-! # Concrete costs and advantages of the salted signature reductions

For each supported signing experiment the same pair of raw adversaries
satisfies the advantage inequality and both uniform machine cost bounds. -/
namespace Foundations.SaltedTwoMachineCost
open SigabaNeo Cslib SaltedTargetRelay
open SaltedNativeBridge (signer)
open SaltedKeyGame (publicWord verdict)
open MerkleSlotExtraction (test)

noncomputable def size (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (A : Machine 1) (Q : ℕ) :=
  SaltedNativeCost.size ⟨p,h,s,A⟩+(Signature.paramsWord b).length+Q

theorem ordinary : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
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
  obtain ⟨c,e,cc⟩ := SaltedAttackCost.uniform
  obtain ⟨a,t,bc⟩ := SaltedNativeCost.uniform
  refine ⟨max a c,max t e,?_⟩
  intro p h b s hw hm A Q _ hq
  obtain ⟨k,hk,j,adv⟩ := SaltCollisionSecurity.security p h b s hw hm A Q hq
  refine ⟨k,hk,j,?_,?_,adv⟩
  · apply (bc p h s A).trans
    apply Nat.mul_le_mul (le_max_left ..)
    have lower : SaltedNativeCost.size ⟨p,h,s,A⟩+1≤size p h b s A Q+1 := by unfold size;omega
    apply (Nat.pow_le_pow_left lower t).trans
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)
  · have hC := cc ⟨p,h,b,s,A,Q,k,hk,j,true⟩
    apply hC.trans
    exact Nat.mul_le_mul (le_max_right ..) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))

theorem enhanced : ∃ c e : ℕ, ∀ (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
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
  obtain ⟨c,e,cc⟩ := SaltedAttackCost.uniform
  obtain ⟨a,t,bc⟩ := EnhancedSaltCost.uniform
  refine ⟨max a c,max t e,?_⟩
  intro p h b s hw hm A Q _ hq
  obtain ⟨k,hk,j,adv⟩ := EnhancedSaltReduction.security p h b s hw hm A Q hq
  refine ⟨k,hk,j,?_,?_,adv⟩
  · apply (bc p h s A).trans
    apply Nat.mul_le_mul (le_max_left ..)
    have lower : SaltedNativeCost.size ⟨p,h,s,A⟩+1≤size p h b s A Q+1 := by unfold size;omega
    apply (Nat.pow_le_pow_left lower t).trans
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)
  · have hC := cc ⟨p,h,b,s,A,Q,k,hk,j,false⟩
    apply hC.trans
    exact Nat.mul_le_mul (le_max_right ..) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))

end Foundations.SaltedTwoMachineCost
