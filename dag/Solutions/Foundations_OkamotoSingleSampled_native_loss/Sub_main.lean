import Definitions.Def_Foundations_OkamotoSingleSampled

namespace Foundations.OkamotoSingleSampled
open SigabaNeo Cslib Probability OkamotoActive DLog OkamotoCollisionTape OkamotoSingleActive
open SigmaNativeFinalResume SigmaNativeProbeCapture SigmaMachineRewind
open scoped ENNReal Cslib.Probability.PMF
variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
variable {C S : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ ZMod P.q)
variable (A : Attack C (ZMod P.q) S P.q) (probe : Probe P S)
open OkamotoAdaptiveFork (loss event)

theorem _root_.solution (p : SigmaProtocol.Params) (J : ZMod P.q → Impl SigmaProtocol.sig) (M : Machine 5)
    (input : ZMod P.q × ZMod P.q → List Bool) (codec : Codec C (ZMod P.q) (ZMod P.q × ZMod P.q))
    (check : ZMod P.q × ZMod P.q → List Bool → C → List Bool → Bool) (t k : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let att := SigmaSingleActive.final M codec check
    let f := realProbe P v p J M input
    let ε := (attempt P ι att f true).toReal
    let δ := loss t M.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ)) ≤
      (sampledGame P v ι att f k true).toReal+δ+loss k 1 P.q := by
  apply security <;> assumption

end Foundations.OkamotoSingleSampled
