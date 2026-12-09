import Definitions.Def_Foundations_Impl_DDHOT_Algorithm_s1
import Definitions.Def_Foundations_Impl_DDHOT_Algorithm_r1
import Definitions.Def_Foundations_Impl_DDHOT_Algorithm_s2
import Definitions.Def_Foundations_Impl_DDHOT_Algorithm_r2

/-! # Uniform tape implementation of the four DDH OT algorithms -/
namespace Foundations.DDHOT.Tape
open SigabaNeo

noncomputable def implementation (P : DLog.ZpParams) (k t : ℕ) : Impl OT.sig where
  machine a := if a = 0 then s1M P k t else if a = 1 then r1M P k t
    else if a = 2 then s2M P k t else r2M P k t
  deterministic := by
    intro a _
    split_ifs
    · exact SchnorrM.deterministic_machB (s1Shape P k t) _
    · exact SchnorrM.deterministic_machB (r1Shape P k t) _
    · exact SchnorrM.deterministic_machB (s2Shape P k t) _
    · exact SchnorrM.deterministic_machB (r2Shape P k t) _

theorem laws_implementation (P : DLog.ZpParams) (hv : P.Valid) (k t : ℕ) :
    Laws P k t (implementation P k t) := by
  constructor
  · intro i j s h
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact run_s1 P hv k t i j s h
  · intro σ r δ h
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact run_r1 P hv k t σ r δ h
  · intro i j s u h
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact run_s2 P hv k t i j s u h
  · intro σ r δ β c₀ c₁ h
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ (by decide)
    exact run_r2 P hv k t σ r δ β c₀ c₁ h

theorem cost_implementation (P : DLog.ZpParams) (k t : ℕ) :
    OT.cost (implementation P k t) ≤ 4 * ElGamalM.ElG.KM * (P.width+k+t+1)^4 := by
  change (s1M P k t).time + (r1M P k t).time + (s2M P k t).time + (r2M P k t).time + ((s1M P k t).descLen + (r1M P k t).descLen + (s2M P k t).descLen + (r2M P k t).descLen) ≤ _
  rw [Nat.mul_assoc]
  have hs1 := s1Cost P k t
  have hr1 := r1Cost P k t
  have hs2 := s2Cost P k t
  have hr2 := r2Cost P k t
  unfold Machine.cost at *
  omega

end Foundations.DDHOT.Tape
