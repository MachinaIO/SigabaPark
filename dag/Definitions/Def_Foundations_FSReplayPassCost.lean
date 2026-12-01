import Definitions.Def_Foundations_FSReplayPass

/-! # Uniform two-port replay cost for identification and signature extraction
The loader reads two frames, including every saved private bit and the
public input. Its cost is linear in the source machine cost plus the
serialized input length. The transition table covers both original ports. -/
namespace Foundations.FSReplayPassCost
open Cslib SigabaNeo ROM IDReplayNative

theorem uniform : ∃ K : ℕ,∀ (A : Machine 2) (w : Word),
    (IDReplayNative.machine A (FSReplayPass.bound A w)).cost ≤ K*(A.cost+w.length+1) := by
  let F := Fintype.card Fixed+6
  refine ⟨27*F*(F+20)+100,?_⟩
  intro A w
  let B := FSReplayPass.bound A w
  have positive : 1≤A.states := Fin.pos A.machine.initial
  have epos : 1≤Machine.entryBits A.tapes A.states 2 := by unfold Machine.entryBits;omega
  have states : (machine A B).states=Fintype.card Fixed+3*(A.states+1) := by
    change Fintype.card (Control A.states)=_;simp [Control,Fintype.card_option,Fintype.card_prod]
  have upper : (machine A B).states≤A.states*F := by rw [states];unfold F;nlinarith
  have sz : Nat.size (machine A B).states≤Nat.size A.states+F :=
    ((Nat.size_le_size upper).trans (SigabaNeo.size_mul_le' ..)).trans
      (Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _)
  have tapes : (machine A B).tapes=A.tapes+3 := rfl
  have e : Machine.entryBits (machine A B).tapes (machine A B).states 2 ≤ (F+20)*Machine.entryBits A.tapes A.states 2 := by
    rw [tapes];unfold Machine.entryBits at *;nlinarith
  have ds : (machine A B).descLen≤27*F*(F+20)*A.descLen := by
    unfold Machine.descLen
    calc _ ≤ 6*(A.states*F)*3^(A.tapes+3)*3^2*((F+20)*Machine.entryBits A.tapes A.states 2) := by gcongr <;> omega
         _ = _ := by rw [pow_add];ring
  have clk : (machine A B).time=13*(2*(A.time+w.length)+3) := rfl
  change (machine A B).time+(machine A B).descLen≤_
  rw [clk];unfold Machine.cost
  have hD := Nat.mul_le_mul_left (27*F*(F+20)) (show A.descLen≤A.time+A.descLen+w.length+1 by omega)
  rw [Nat.add_mul];omega
end Foundations.FSReplayPassCost
