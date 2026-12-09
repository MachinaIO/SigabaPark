import Definitions.Def_Foundations_Impl_GenericThresholdDec_Bounds

/-! # Sharing correctness on the advertised threshold plaintext domain -/
namespace Foundations.GenericThresholdDec
open SigabaNeo
open GenericThresholdSig (Word)

/-- Every allowed message reconstructs from every honest qualified set. -/
def SharingCorrectOnMessages (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) : Prop :=
  ∀ m, ThresholdDec.IsMsg p m → ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support,
    ∀ J, Threshold.IsIndexSet p.n p.t J → ∃ xs, SecretSharing.restrict (sp p) J w = some xs ∧
      SecretSharing.combine (Z:=words) (sp p) S J xs m = 1

theorem unbounded_words (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) :
    ¬ SecretSharing.Correct (Z:=words) (sp p) S := by
  intro h
  let T := (S.machine SecretSharing.Alg.combine).time
  let m : Word := List.replicate (T+1) false
  obtain ⟨w,hw⟩ := (SecretSharing.share (Z:=words) (sp p) S m).support_nonempty
  obtain ⟨J,hJ⟩ := SecretSharing.exists_indexSet (sp p)
  obtain ⟨xs,_,hr⟩ := h m w hw J hJ
  have hs : m ∈ (SecretSharing.combine (Z:=words) (sp p) S J xs).support := by
    rw [(PMF.apply_eq_one_iff ..).mp hr]; rfl
  have hlen : m.length ≤ T := ElGamalR.length_out1_le S SecretSharing.Alg.combine _ _ _ hs
  simp [m] at hlen

end Foundations.GenericThresholdDec
