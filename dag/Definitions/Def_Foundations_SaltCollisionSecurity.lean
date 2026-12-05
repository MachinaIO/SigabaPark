import Definitions.Def_Foundations_SaltCollisionReduction
import Definitions.Def_Foundations_SigChallengeIDLaws
import Mathlib.Data.Set.Finite.List

/-! # Salted signature security against two raw adversaries

A supported signing key pair and a legal-query ordinal attain at least the
average collision success. Fixing these bounded words gives the exact Q loss
for arbitrary positive Q with a clocked fair-coin machine. -/
namespace Foundations.SaltCollisionSecurity
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay SaltCollisionReduction
open SaltedNativeBridge (signer)
open SaltedKeyGame (publicWord verdict)
open SaltedRawSecurity (valid)
open RandomizedDigestSign (input)
open MerkleSlotExtraction (test)

theorem select {α : Type} (μ : PMF α) (fin : μ.support.Finite) (f : α → PMF Bool) :
    ∃ a∈μ.support,(μ.bind f) true≤f a true := by
  classical
  obtain ⟨a,ha,best⟩ := fin.toFinset.exists_max_image (fun a => f a true) (by simpa using μ.support_nonempty)
  refine ⟨a,by simpa using ha,?_⟩
  have bound : (μ.bind f) true≤(μ.bind fun _ => f a) true := by
    simp only [PMF.bind_apply]
    apply tsum_le_tsum; intro x
    by_cases mem : x∈μ.support
    · exact mul_le_mul_of_nonneg_left (best x (by simpa using mem)) zero_le
    · have zero : μ x=0 := by simpa using mem
      simp [zero]
  simpa using bound

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : 2*p.keyLen+2*p.digestLen+2∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : A.time≤Q) :
    ∃ k∈(Signature.keyGen b s).support, ∃ j : Fin Q,
      let H := NativeSaltedSignature.digest p h
      let real := (Signature.keyGen b s).bind fun z =>
        (A.runWith (honest p (fun r m => signer b s z.2 (input H r m))) (publicWord b z.1) []).map
          (test (valid p H (verdict b s z.1)))
      real true ≤ ((Signature.forgeExp b s none (SaltedNativeSecurity.reducer p h s A)).map (test (Signature.Wins b))) true +
        (Q:ENNReal)*(TCRHash.tcrExp p h (attack p h b s k A Q j.val)) true := by
  have bnd := SaltedNativeSecurity.security p h b s hw hm A Q hq
  rw [averaged] at bnd
  let n := (s.machine Signature.Alg.keyGen).time
  have fin : (Signature.keyGen b s).support.Finite :=
    ((List.finite_length_le Bool n).prod (List.finite_length_le Bool n)).subset
      (fun k hk => SigChallengeID.sig_sizes b s k hk)
  obtain ⟨k,hk,ok⟩ := select (Signature.keyGen b s) fin (fun k =>
    (uniformOfFintype (Fin Q)).bind (fun j => TCRHash.tcrExp p h (attack p h b s k A Q j.val)))
  obtain ⟨j,_,best⟩ := select (uniformOfFintype (Fin Q)) (Set.toFinite _) (fun j =>
    TCRHash.tcrExp p h (attack p h b s k A Q j.val))
  exact ⟨k,hk,j,bnd.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ok.trans best) zero_le) _)⟩

end Foundations.SaltCollisionSecurity
