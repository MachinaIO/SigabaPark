import Definitions.Def_Foundations_AKERegistrationDomains
import Definitions.Def_Foundations_FDHNativeRelay

/-! # Adversary-clock domain substitution in both complete AKE1 experiments
Assume explicitly that the CA supports every message length through
certBound g A.time. Replacing both registration handlers by ones that sign
only messages in the CA domain preserves the entire experiment, even when
the adversary adaptively chooses identities and unvalidated public keys.
-/
namespace Foundations.AKERegistrationGame
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains

noncomputable def guarded (g : Config) (n : ℕ) : Driver State :=
  {driver g n with step := fun q s =>
    let next := {s with ticks:=s.ticks+1}
    if q.1=0 then registration g q.2 next else
    if q.1=1 then corruptRegistration g q.2 next else step g n q s}

theorem whole (g : Config) (n : ℕ) (A : Machine 7) (pf : Partner) (ideal : Bool)
    (cover : Covers g.a.msgLens (certBound g A.time)) (input : W) (s : State × List Record) :
    A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input s =
      A.runWith (deliver (guarded g n) pf (uniformWord g.keyLen) static ideal) input s := by
  apply FDHNativeRelay.agree_calls
  intro q hq
  funext st
  have law : (driver g n).step q st.1=(guarded g n).step q st.1 := by
    have h := register_eq g A cover q.2 {st.1 with ticks:=st.1.ticks+1} hq
    by_cases a : q.1=0
    · simp [driver,guarded,step,a,h.1]
    · by_cases b : q.1=1
      · simp [driver,guarded,step,a,b,h.2]
      · simp [guarded,a,b,driver]
  unfold deliver
  rw [law]
  rfl

theorem experiment_eq (g : Config) (n : ℕ) (A : Machine 7) (pf : Partner)
    (cover : Covers g.a.msgLens (certBound g A.time)) (ideal : Bool) (params : W) :
    experiment (driver g n) pf (uniformWord g.keyLen) static ideal A params=
      experiment (guarded g n) pf (uniformWord g.keyLen) static ideal A params := by
  unfold experiment
  apply Probability.PMF.bind_congr_on_support
  intro s _
  rw [whole g n A pf ideal cover]
  rfl

end Foundations.AKERegistrationGame
