import Definitions.Def_Foundations_EnhancedSaltKeys
import Definitions.Def_Foundations_SaltedNativeCost

/-! # Enhanced salted-signature security with native hash and signature machines

The compatibility condition admits digestLen in the base message space. One legal signing slot suffices for a one-time client, giving unit collision loss. -/
namespace Foundations.EnhancedSaltNative
open SigabaNeo Cslib SaltedTargetRelay EnhancedSaltKeys
open SaltedNativeBridge (signer)
open SaltedKeyGame (publicWord verdict)
open EnhancedSaltRaw (valid)
open SaltedNativeSecurity (bound cap hashM)
open MerkleSlotExtraction (test)
noncomputable def reducer (p : TCRHash.Params) (h : Impl TCRHash.sig) (s : Impl Signature.sig) (A : Machine 1) :=
  SaltedReducerGame.reducer false (cap p h A) p.keyLen (hashM p h) p.msgLens.toList A (s.machine Signature.Alg.sign).time

theorem securityQueries (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : p.digestLen∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : ∀ k∈(Signature.keyGen b s).support, ∀ z∈(A.runWith (honest p (fun r m => signer b s k.2 (NativeSaltedSignature.digest p h r m))) (publicWord b k.1) []).support, z.2.length≤Q) :
    let H := NativeSaltedSignature.digest p h
    let real := (Signature.keyGen b s).bind fun k =>
      (A.runWith (honest p (fun r m => signer b s k.2 (H r m))) (publicWord b k.1) []).map
        (test (valid p H (verdict b s k.1)))
    real true ≤ ((Signature.forgeExp b s none (reducer p h s A)).map (test (Signature.Wins b))) true +
      (Q:ENNReal)*(EnhancedSaltTarget.game p h (challenger p h b s A Q)) true := by
  apply EnhancedSaltKeys.security
  · unfold cap bound;omega
  · unfold cap;omega
  · intro r m hr hm'
    apply (NativeSaltedSignature.evaluate p h (bound p) m r (by unfold bound;omega)
      (by have := EtMR.le_maxL p.msgLens hm';unfold bound;omega) (by unfold bound;omega)).trans
    exact Classical.choose_spec (NativeSaltedSignature.pointMass p h r m)
  · intro r m hr hm'
    have hv := hw r m hr hm'
    rw [Classical.choose_spec (NativeSaltedSignature.pointMass p h r m)] at hv
    have hd := HashSign.of_prob_pure_eq_one _ _ hv
    change (NativeSaltedSignature.digest p h r m).length=p.digestLen at hd
    simpa [Signature.IsMsg,HasLen,hd] using hm
  · unfold cap;omega
  · exact hq

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : p.digestLen∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : A.time≤Q) :
    let H := NativeSaltedSignature.digest p h
    let real := (Signature.keyGen b s).bind fun k =>
      (A.runWith (honest p (fun r m => signer b s k.2 (H r m))) (publicWord b k.1) []).map
        (test (valid p H (verdict b s k.1)))
    real true ≤ ((Signature.forgeExp b s none (reducer p h s A)).map (test (Signature.Wins b))) true +
      (Q:ENNReal)*(EnhancedSaltTarget.game p h (challenger p h b s A Q)) true := by
  exact securityQueries p h b s hw hm A Q (fun k _ z hz => (SaltedRawSecurity.length p _ A _ z hz).trans hq)

end Foundations.EnhancedSaltNative
