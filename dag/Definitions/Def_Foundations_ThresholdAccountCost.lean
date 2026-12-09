import Definitions.Def_Foundations_ThresholdAccountMachine

/-! Uniform time and description bound for all four channels of the
nonframing reduction. Bounds depend only on lengths, never on key bits. -/
set_option maxHeartbeats 800000
namespace Foundations.ThresholdAccountMachine.Parameters
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MRoutine
open ThresholdAdaptiveMachine (clock family)
open ThresholdAdaptiveCost (units forwardTime forwardStates)
open ThresholdAccountPorts
variable (d : Parameters)

def count (Q : ℕ) := d.pre.length+d.post.length+100*(d.limit+1)+
  ThresholdSignatureGate.count Q d.p.n d.p.t d.B d.j+4*d.outputCap+9+
  ThresholdPublicKeyPort.count d.before d.afterKey d.skip d.keyCap+2

theorem code_bound (Q : ℕ) (i : Fin 3) : (d.code Q i).LoopFree ∧ (d.code Q i).pcount≤d.count Q := by
  fin_cases i
  · obtain ⟨h,_,sz⟩ := fetch_shape d.pre d.post d.limit
    exact ⟨h,sz.trans (by unfold count;omega)⟩
  · obtain ⟨h,_,sz⟩ := clipped_shape Q d.p.n d.p.t d.B d.j d.outputCap
    exact ⟨h,sz.trans (by unfold count;omega)⟩
  · obtain ⟨h,_,sz⟩ := ThresholdSessionInit.shape d.before d.afterKey d.skip d.keyCap
    exact ⟨h,sz.trans (by unfold count;omega)⟩

def driverBound (c : ℕ) := 4*(d.inputCap+d.outputCap+QFetchU.factor 1 0 d.readCap*c+39)^7
def stageBound (Q R : ℕ) :=
  let h := d.count Q
  1+d.reply R+forwardTime Q (d.reply R) d.limit+forwardStates Q (d.reply R)+
    3*(60*h+h*(2*(Q+d.limit+h)+5))
def work (c R : ℕ) :=
  let Q := d.driverBound c
  HashSignS.factK 4 1 (3^39+1)*(d.stageBound Q R)^20*Q

theorem cost (A : Machine 1) (R : ℕ) : (d.machine A R).cost ≤ d.work A.cost R := by
  let V := d.driver A
  let P := d.programs V.time
  let L := d.reply R
  let Y := units P V.time L d.limit
  let Q := d.driverBound A.cost
  have vc : V.cost≤Q := SigChallengeIDHostDriver.cost ..
  have vt : V.time≤Q := (show V.time≤V.cost by unfold Machine.cost;omega).trans vc
  have countMono : d.count V.time≤d.count Q := by
    unfold count ThresholdSignatureGate.count ThresholdSignatureFinish.count
    gcongr
  have sub (i : Fin 3) : (P i).size+(P i).timeBoundT (fun _ => V.time+d.limit) ≤
      60*d.count Q+d.count Q*(2*(Q+d.limit+d.count Q)+5) := by
    obtain ⟨hf,sz⟩ := d.code_bound V.time i
    have size := sz.trans countMono
    apply add_le_add ((DHM.size_le_of_loopFree hf).trans (Nat.mul_le_mul_left _ size))
    exact (timeBoundT_le_pcount _ hf _ (fun _ => le_refl _)).trans (by gcongr)
  have monoF {u v : ℕ} (h : u≤v) (l b : ℕ) : forwardTime u l b ≤ forwardTime v l b ∧ forwardStates u l ≤ forwardStates v l := by
    simp only [forwardTime,forwardStates,RejectionForward.work,RejectionForward.cap,RejectionForward.prepCount,queryTime]
    constructor <;> gcongr
  have cap : Y≤d.stageBound Q R := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sub i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    exact add_le_add (add_le_add (add_le_add_right (monoF vt L d.limit).1 _) (monoF vt L d.limit).2) sum
  have hy : 1≤Y := by unfold Y units;omega
  have hl : L≤Y := by unfold Y units;omega
  have lim := (Nat.le_self_pow (by decide : 4≠0) Y).trans (show Y^4≤(3^39+1)*Y^4 from Nat.le_mul_of_pos_left _ (by positivity))
  have h := ThresholdAdaptiveCost.aggregate P V.time L d.limit
  have hf := HashSignS.factor_gen (family P V.time L d.limit) (clock P V.time L d.limit) L 0 (3^39+1) Y hy
    (h.1.trans lim) (h.2.trans lim) (hl.trans lim) (by omega)
    (by have hp : 1≤Y^4 := Nat.one_le_pow _ _ hy;nlinarith)
  apply (InlineFwd.cost_fwdMachine_le (m:=39) (family P V.time L d.limit) V [] (clock P V.time L d.limit) L).trans
  exact (Nat.mul_le_mul hf vc).trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 20)))

end Foundations.ThresholdAccountMachine.Parameters
