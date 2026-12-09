import Definitions.Def_Foundations_FSRandomDispatch

/-! # Uniform cost of the single-machine ROM dispatcher
The description bound counts every sampled branch and its countdown states.
For the verifier-inclusive dyadic cover the resulting factor is polynomial
in the guest clock. The bound includes the prefix clock and the complete
oracle transition table. -/
namespace Foundations.FSDispatchCost
open Cslib SigabaNeo FSRandomDispatch

def factor (k : ℕ) := (k+1)*2^k+5*2^k*(2^k+2)+k+4

theorem cost {ops : ℕ} (k : ℕ) (port : Fin ops) (A : Machine ops) :
    (machine k port A).cost≤(factor k*(factor k+1)+factor k)*A.cost := by
  let N := 2^k
  let f := factor k
  have sa : 1≤A.states := by have := A.machine.initial.isLt;omega
  have rows : (∑ i : I k,Fintype.card (FSPhaseDispatch.St i.val (Fin A.states)))≤N*((N+2)*5*A.states) := by
    calc _ ≤ ∑ _ : I k, (N+2)*5*A.states := by
            apply Finset.sum_le_sum;intro i _
            have h : i.val≤N := i.isLt.le
            simp only [FSPhaseDispatch.St,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
            nlinarith
         _ = _ := by simp [N,I]
  let n := Fintype.card (State k (Fin A.states))
  have nn : n≤A.states*f := by
    change Fintype.card ((Fin (k+1) × I k) ⊕ (Σ i : I k,FSPhaseDispatch.St i.val (Fin A.states)))≤_
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin]
    rw [show Fintype.card (I k)=N by simp [I,N]]
    have base := Nat.mul_le_mul_left ((k+1)*N) sa
    dsimp [f,factor,N] at *;nlinarith
  have sizes : Nat.size n≤Nat.size A.states+f :=
    ((Nat.size_le_size nn).trans (SigabaNeo.size_mul_le' ..)).trans
      (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have eb : Machine.entryBits A.tapes n ops≤(f+1)*Machine.entryBits A.tapes A.states ops := by
    unfold Machine.entryBits;nlinarith
  have desc : (machine k port A).descLen≤f*(f+1)*A.descLen := by
    rw [machine,Machine.descLen_ofPTMOps]
    change 6*n*3^A.tapes*3^ops*Machine.entryBits A.tapes n ops≤_
    calc _ ≤ 6*(A.states*f)*3^A.tapes*3^ops*((f+1)*Machine.entryBits A.tapes A.states ops) := by gcongr
         _ = _ := by unfold Machine.descLen;ring
  have pos : 1≤A.cost := by
    have entry : 1≤Machine.entryBits A.tapes A.states ops := by unfold Machine.entryBits;omega
    have posD : 0<A.descLen := by unfold Machine.descLen;positivity
    unfold Machine.cost;omega
  have small : k+4≤f := by unfold f factor;omega
  have rem : k+1≤f*A.cost := by nlinarith
  have t : 3*A.time+1+k ≤ 3*A.time+f*A.cost := by omega
  change 3*A.time+1+k+(machine k port A).descLen ≤_
  have fa : 3≤f*(f+1) := by nlinarith
  have clk := Nat.mul_le_mul_right A.time fa
  change _≤(f*(f+1)+f)*A.cost
  calc _ ≤ f*(f+1)*A.time + f*(f+1)*A.descLen + f*A.cost := by omega
       _ = _ := by unfold Machine.cost;ring
end Foundations.FSDispatchCost
