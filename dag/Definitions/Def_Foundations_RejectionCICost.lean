import Definitions.Def_Foundations_RejectionCIMachine

/-! Explicit polynomial clock and description-length bounds for every
inliner of the single-channel CI machine in Boneh–Shoup Theorem 9.1. -/
namespace Foundations.RejectionCICost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (work cap)

def poly (states clock answer init : ℕ) : ℕ :=
  let Z := 1+4*(10+states)
  (120 * (360*3^13*(Z+4)*(66+Z) + (clock+2*answer+38)) + (2*init+1)) *
    ((2*init+2)*(2*init+3))

theorem inliner {n m : ℕ} (H : Fin n → Relay.FwdRoutine (3+3) m)
    (Q L l S C : ℕ) (hn : n ≤ 4) (hm : m ≤ 2) (hc : Q ≤ C)
    (hs : ∀ i, Fintype.card (H i).State ≤ S) :
    InlineFwd.fwdFactor0 H Q L l * InlineFwd.wsFactor l ≤ poly S C L l := by
  let Z := 1+4*(10+S)
  let z := 1+∑ i, (9+(InlineFwd.H₀ H i).states)
  have hf (i : Fin n) : (InlineFwd.H₀ H i).states = Fintype.card (H i).State+1 := Fintype.card_option
  have hz : z ≤ Z := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.add_le_add_left (Nat.add_le_add_right (hs i) 1) 9)
    simp only [z,Z,hf]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    have := Nat.mul_le_mul_right (9+(S+1)) hn
    omega
  have hsz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hpow : 3^(2*n+2+3) ≤ 3^13 := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : linDescFactor (InlineFwd.H₀ H) ≤ 360*3^13*(Z+4)*(66+Z) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (Nat.add_le_add_right hz 4))
      (show 4*(2*n+2+3)+14+Nat.size z ≤ 66+Z by omega)
  have hc' : InlineFwd.chanFactor m ≤ 120 := by interval_cases m <;> decide
  have ht : linFactor (InlineFwd.H₀ H) Q L ≤ 360*3^13*(Z+4)*(66+Z)+(C+2*L+38) := by
    unfold linFactor; omega
  have hw : InlineFwd.wsFactor l ≤ (2*l+2)*(2*l+3) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 2)
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hc' ht) _) hw

def fwCount (Q L : ℕ) := 8*Q+3*L+32

theorem fw_counts (d : Bool) (Q L : ℕ) :
    (RejectionCIForward.pre d Q L).pcount ≤ fwCount Q L ∧
    RejectionCIForward.post.pcount ≤ fwCount Q L := by
  have hp := (RejectionForward.pcounts Q L 0).1
  cases d <;> simp [RejectionCIForward.pre,RejectionCIForward.post,RejectionCIPhase.tick,
    RejectionCPA.denied,Prog.nop,pcount,DHM.pcount_emitW,hp,RejectionForward.prepCount,fwCount] <;> omega

theorem fw_time (d : Bool) (Q L B : ℕ) :
    RejectionCIForward.clock d Q L B ≤ 2*work (fwCount Q L) (RejectionCIForward.budget Q L B) + queryTime Q L := by
  let M := RejectionCIForward.budget Q L B
  have h (P : Prog 6) (hl : P.LoopFree) (hc : P.pcount ≤ fwCount Q L) :
      P.timeBoundT (fun _ => M) ≤ work (fwCount Q L) M :=
    (timeBoundT_le_pcount P hl _ (fun _ => le_refl M)).trans (Nat.mul_le_mul hc (by omega))
  have a := h _ (RejectionCIForward.pre_lf d Q L) (fw_counts d Q L).1
  have b := h _ RejectionCIForward.post_lf (fw_counts d Q L).2
  unfold RejectionCIForward.clock; dsimp [M] at a b; omega

def phaseFactor (Q T L j : ℕ) :=
  let B := RejectionCIWrapper.storeCap Q j
  let S := 120*fwCount Q L + 12 + 60*(2*T+10)
  let C := 2*work (fwCount Q L) (RejectionCIForward.budget Q L B) + queryTime Q L + RejectionCIFinal.clock T B
  poly S C (max T L) (j+1)

theorem phase (D : Machine 4) (T L j : ℕ) :
    (RejectionCIWrapper.machine D T L j).cost ≤ phaseFactor D.time T L j * D.cost := by
  apply (RejectionCIWrapper.cost D T L j).trans
  apply Nat.mul_le_mul_right
  let Q := D.time
  let B := RejectionCIWrapper.storeCap Q j
  apply inliner _ _ _ _ _ _ (by decide) (by decide)
  · have a := fw_time false Q L B
    have b := fw_time true Q L B
    unfold RejectionCIWrapper.limit; dsimp [B,Q] at a b; omega
  · intro i
    rw [RejectionCIWrapper.handlers]
    split
    · rw [RejectionCIForward.routine,states_seqQ]
      change (RejectionCIForward.pre _ Q L).size + 12 + RejectionCIForward.post.size ≤ _
      have a := (DHM.size_le_of_loopFree (RejectionCIForward.pre_lf (decide (i.val ≠ 0)) Q L)).trans
        (Nat.mul_le_mul_left 60 (fw_counts _ Q L).1)
      have b := (DHM.size_le_of_loopFree RejectionCIForward.post_lf).trans (Nat.mul_le_mul_left 60 (fw_counts false Q L).2)
      dsimp [Q] at a b ⊢; omega
    · exact (RejectionCIFinal.states _ T B).trans (Nat.le_add_left ..)

def adapterCount (p : Cipher.Params) (Q L : ℕ) := 64*(RejectionCPA.weight (p.msgLens.sort (· ≤ ·))+1) +
  32*(Q+L+(RejectionCIAdapter.invalid p).length+1)+64

theorem adapt_counts (p : Cipher.Params) (b : Bool) (Q L : ℕ) :
    (RejectionCIAdapter.pre p b Q L).pcount ≤ adapterCount p Q L ∧
      RejectionCIAdapter.post.pcount ≤ adapterCount p Q L := by
  have a := RejectionCPA.search_count (p.msgLens.sort (· ≤ ·))
  have h := RejectionSelected.count_le b Q L
  simp only [RejectionCIAdapter.pre,RejectionAdmission.check,RejectionCIAdapter.badPrep,pcount,Prog.nop,
    DHM.pcount_emitW,List.length_append,MultiTapeTM.length_frame,List.length_replicate]
  simp only [RejectionAdmission.slots,Bool.false_eq_true,ite_false]
  have r := RejectionCPA.room_count 1 1
  unfold adapterCount RejectionSelected.prepBound at *
  simp [RejectionCIAdapter.post,pcount]; omega

def adapterFactor (p : Cipher.Params) (Q L : ℕ) :=
  let C := adapterCount p Q L
  let N := RejectionCIAdapter.bound p Q
  poly (120*C+12) (2*work C (cap N L 0)+queryTime N L) L 0

theorem adapter (p : Cipher.Params) (b : Bool) (L : ℕ) (C : Machine 1) :
    (RejectionCIMachine.adapt p b L C).cost ≤ adapterFactor p C.time L * C.cost := by
  let Q := C.time
  let N := RejectionCIAdapter.bound p Q
  let M := cap N L 0
  let S := adapterCount p Q L
  apply (InlineFwd.cost_fwdMachine_le (fun _ => RejectionCIAdapter.routine p b Q L) C [] _ L).trans
  apply Nat.mul_le_mul_right
  apply inliner _ _ _ _ _ _ (by decide) (by decide)
  · have h (P : Prog 6) (hl : P.LoopFree) (hc : P.pcount ≤ S) :
        P.timeBoundT (fun _ => M) ≤ work S M :=
      (timeBoundT_le_pcount P hl _ (fun _ => le_refl M)).trans (Nat.mul_le_mul hc (by omega))
    have a := h _ (RejectionCIAdapter.lf p b Q L) (adapt_counts p b Q L).1
    have b' := h _ (show RejectionCIAdapter.post.LoopFree by simp [RejectionCIAdapter.post,LoopFree]) (adapt_counts p b Q L).2
    change (RejectionCIAdapter.pre p b Q L).timeBoundT (fun _ => M) + queryTime N L + RejectionCIAdapter.post.timeBoundT (fun _ => M) ≤ 2*work S M + queryTime N L
    omega
  · intro i
    rw [RejectionCIAdapter.routine,states_seqQ]
    change (RejectionCIAdapter.pre p b Q L).size + 12 + RejectionCIAdapter.post.size ≤ 120*S+12
    have a := (DHM.size_le_of_loopFree (RejectionCIAdapter.lf p b Q L)).trans (Nat.mul_le_mul_left 60 (adapt_counts p b Q L).1)
    have b' := (DHM.size_le_of_loopFree (show RejectionCIAdapter.post.LoopFree by simp [RejectionCIAdapter.post,LoopFree])).trans
      (Nat.mul_le_mul_left 60 (adapt_counts p b Q L).2)
    dsimp [S]; omega

noncomputable def factor (p : Cipher.Params) (one : Bool) (Te : ℕ) (A : Machine 2) (j : ℕ) :=
  let D := RejectionCIDriver.machine A (Te+1)
  let F := RejectionCIWrapper.machine D A.time (Te+1) j
  let C := RejectionCPA.machine p one Te F
  adapterFactor p C.time (Te+1) * (RejectionCPA.factor p F.time Te *
    (phaseFactor D.time A.time (Te+1) j * RejectionCIDriver.factor A.time (Te+1)))

theorem cost (p : Cipher.Params) (one b : Bool) (Te : ℕ) (A : Machine 2) (j : ℕ) :
    (RejectionCIMachine.machine p one b Te A j).cost ≤ factor p one Te A j * A.cost := by
  let D := RejectionCIDriver.machine A (Te+1)
  let F := RejectionCIWrapper.machine D A.time (Te+1) j
  let C := RejectionCPA.machine p one Te F
  have hD := RejectionCIDriver.cost A (Te+1)
  have hF := (phase D A.time (Te+1) j).trans (Nat.mul_le_mul_left _ hD)
  have hC := (RejectionCPA.cost_le p one Te F).trans
    (Nat.mul_le_mul (RejectionCPA.costFactor_le p one F.time Te) hF)
  have h := (adapter p b (Te+1) C).trans (Nat.mul_le_mul_left _ hC)
  simpa only [RejectionCIMachine.machine,factor,D,F,C,Nat.mul_assoc] using h

end Foundations.RejectionCICost
