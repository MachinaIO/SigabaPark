import Definitions.Def_Foundations_SaltedKeyGame
import Definitions.Def_Foundations_SaltedUniformCost

/-! # Native TCR hashing in the randomized digest security reduction

The evaluator, signing-host reducer and query and message clocks are explicit.
The sole message-space compatibility condition admits the fixed length of a
framed salt/digest pair in the base signature scheme. -/
namespace Foundations.SaltedNativeSecurity
open SigabaNeo Cslib SaltedTargetRelay SaltedNativeBridge SaltedRawSecurity SaltedKeyGame
open RandomizedDigestSign (input)
open MerkleSlotExtraction (test)
def bound (p : TCRHash.Params) := (TCRHash.paramsWord p).length+p.keyLen+EtMR.maxL p.msgLens
noncomputable def hashM (p : TCRHash.Params) (h : Impl TCRHash.sig) := NativeSaltedSignature.evaluator p h (bound p)
noncomputable def cap (p : TCRHash.Params) (h : Impl TCRHash.sig) (A : Machine 1) := bound p + (hashM p h).time + A.time
noncomputable def reducer (p : TCRHash.Params) (h : Impl TCRHash.sig) (s : Impl Signature.sig) (A : Machine 1) :=
  SaltedReducerGame.reducer true (cap p h A) p.keyLen (hashM p h) p.msgLens.toList A (s.machine Signature.Alg.sign).time

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : 2*p.keyLen+2*p.digestLen+2∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : A.time≤Q) :
    let H := NativeSaltedSignature.digest p h
    let real := (Signature.keyGen b s).bind fun k =>
      (A.runWith (honest p (fun r m => signer b s k.2 (input H r m))) (publicWord b k.1) []).map
        (test (valid p H (verdict b s k.1)))
    real true ≤ ((Signature.forgeExp b s none (reducer p h s A)).map (test (Signature.Wins b))) true +
      (Q:ENNReal)*(SaltedTargetGame.game p h (challenger p h b s A Q)) true := by
  apply SaltedKeyGame.security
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
    simpa [Signature.IsMsg,HasLen,input,PRFMAC.length_two,hr,hd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm
  · unfold cap;omega
  · exact hq

end Foundations.SaltedNativeSecurity
