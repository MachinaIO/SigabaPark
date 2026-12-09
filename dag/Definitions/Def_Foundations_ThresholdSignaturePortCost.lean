import Definitions.Def_Foundations_ThresholdSignaturePorts

/-! # Uniform time and state bounds for all four assembled signing ports -/
namespace Foundations.ThresholdSignaturePorts.Data
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR MRoutine ElGamalM GGMHM CSM
open ThresholdSigningGate (gate)
open ThresholdSigningRoute (clear)

theorem guard_states {S : Type} [Finite S] (Mc : Machine) (lens : Finset ℕ) (T B t : ℕ)
    (m : MultiTapePTM (nT Mc) Bool S (Fin 1)) :
    Fintype.card (ThresholdGuardedForward.routine Mc lens T B t m).State≤
      2*T+10+60*(3*T+8)+60+Nat.card S+2 := by
  have h := DHM.size_le_of_loopFree (ThresholdSigningGate.bounds lens T).1
  have hc := DHM.size_le_of_loopFree (show clear.LoopFree by trivial)
  have ct := (ThresholdSigningGate.bounds lens T).2.2
  unfold ThresholdGuardedForward.routine ThresholdSigningRoute.engine
  rw [states_fwdF,Nat.card_sum,Nat.card_sum,natCard_takePhase]
  simp only [Nat.card_sum,natCard_option',natCard_takePhase,natCard_prog,Nat.card_unique]
  change _ ≤ _
  change clear.size≤60*1 at hc
  omega

noncomputable def exchangeSize (D : Data) := D.T+nn D.C+ThresholdSigningPort.space D.C D.M D.N+1
noncomputable def control (D : Data) := D.T+D.B+D.outputTime+
  D.setupP.pcount+D.finishP.pcount+D.initP.pcount+D.exchangeSize+10

private theorem grow (T B w : ℕ) (ht : T≤w) (hb : B≤w) :
    (3*T+8)*(2*(B+(3*T+8))+5) ≤ (3*w+8)*(2*(w+(3*w+8))+5) :=
  Nat.mul_le_mul (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem controls (D : Data) (o : Fin 4) : (D.ports o).time≤2000000*D.control^2 ∧
    Fintype.card (D.ports o).State≤2000000*D.control^2 := by
  let w := D.control
  have ht : D.T≤w := by unfold w control;omega
  have hb : D.B≤w := by unfold w control;omega
  have ho : D.outputTime≤w := by unfold w control;omega
  have hw : 10≤w := by unfold w control;omega
  have ew : D.exchangeSize≤w := by unfold w control;omega
  have hp (P : Prog 42) (L : ℕ) (hL : L≤w) (hP : P.pcount≤w) (lf : P.LoopFree) :
      (ThresholdPaddedPort.routine 1 D.Mc L D.B P).time≤2000000*w^2 ∧
      Fintype.card (ThresholdPaddedPort.routine 1 D.Mc L D.B P).State≤2000000*w^2 := by
    obtain ⟨t,s⟩ := ThresholdPaddedPort.resources 1 D.Mc L D.B P lf
    have b : (P.pcount+3)*(2*(D.B+(P.pcount+3))+5)≤(w+3)*(2*(w+(w+3))+5) := by gcongr
    unfold takeTime at t
    constructor <;> nlinarith
  fin_cases o
  · exact hp _ _ ht (by unfold w control;omega) (ThresholdSetupPort.shape ..).1
  · have bounds := ThresholdSigningPort.resources D.C D.b D.signer D.B D.T D.left.length D.aux D.Mc
        (NonceRouteWorkspace.pad_left ..) (NonceRouteWorkspace.pad_right ..)
    let t := ExchangeRoutine.clock D.C D.M D.N D.T D.B (ThresholdSigningPort.space D.C D.M D.N) false
    let m := ExchangeRoutine.engine D.C (0:Fin 1) D.Mc D.M D.N (NonceRouteWorkspace.pad_left ..)
      (NonceRouteWorkspace.pad_right ..) D.T D.B false
    change t≤1000000*D.exchangeSize^2 ∧ Fintype.card (fwdF m t).State≤1000000*D.exchangeSize^2 at bounds
    have tm := ThresholdSigningRoute.time_bound D.p.msgLens D.T D.B t
    have st := guard_states D.Mc D.p.msgLens D.T D.B t m
    rw [states_fwdF] at bounds
    have e : D.exchangeSize^2≤w^2 := Nat.pow_le_pow_left ew _
    have b := grow D.T D.B w ht hb
    unfold takeTime at tm
    change ThresholdSigningRoute.clock D.p.msgLens D.T D.B t≤2000000*w^2 ∧
      Fintype.card (ThresholdGuardedForward.routine D.Mc D.p.msgLens D.T D.B t m).State≤2000000*w^2
    constructor <;> nlinarith [bounds.1,bounds.2]
  · exact hp _ _ ho (by unfold w control;omega) (ThresholdSignatureGate.bounds ..).1
  · exact hp _ _ ht (by unfold w control;omega) (ThresholdSessionInit.shape ..).1

end Foundations.ThresholdSignaturePorts.Data
