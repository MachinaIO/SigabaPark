import Definitions.Def_Foundations_ROMStatefulDriver
import Definitions.Def_Foundations_CramerShoup_RedJointCost
import Definitions.Def_Foundations_FSSharedRoutes

/-! Explicit whole-machine bound for the two private channels of the adaptive
Fiat–Shamir simulator, initialized with all three empty cache/log fields. -/
namespace Foundations.FSSharedClock
open SigabaNeo SigabaNeo.Tape.Prog CSM MRoutine EtMR NonceRouteWorkspace MerkleBounds ROMStatefulDriver
abbrev F := Plan 2 0
theorem powers (f : F) (B : ℕ) (hh : ∀ i,(headM f i).cost≤B ∧ (tailM f i).cost≤B) :
    3^tapes f ≤ (B^2)^2 := by
  unfold ROMStatefulDriver.tapes
  rw [←Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ _i : Fin 2,B^2 := by
      apply Finset.prod_le_prod'
      intro i _
      rw [pow_add,pow_two]
      exact Nat.mul_le_mul ((pow_tapes_le _).trans (hh i).1) ((pow_tapes_le _).trans (hh i).2)
    _ = _ := by simp

noncomputable def scale (f : F) (D : Machine 2) (out : ℕ) :=
  let B:=width f D.time out (FSSharedRoutes.state ROM.empty)
  space B+D.time+out+B+100

theorem bound (f : F) (D : Machine 2) (out : ℕ) :
    (ROMStatefulDriver.machine f D out (FSSharedRoutes.state ROM.empty)).cost ≤
      (RedJointCost.factorFor 2 0*(2*scale f D out+(scale f D out^2)^2)^20+6)*InlineFwd.wsFactor 3*D.cost := by
  let B := width f D.time out (FSSharedRoutes.state ROM.empty)
  let X := scale f D out
  let Y := 2*X+(X^2)^2
  have hB : B≤X := by dsimp [X,scale,B];omega
  have hX : 1≤X := by dsimp [X,scale,B];omega
  have hY : X≤Y := by unfold Y;omega
  have hV : space B≤X := by dsimp [X,scale,B];omega
  have hn : nn (carrier B)≤X := by dsimp [X,scale,B,space];omega
  have ht : D.time≤X := by dsimp [X,scale,B];omega
  have bc (i : Fin 2) := limits f i D.time out (FSSharedRoutes.state ROM.empty)
  have h (i : Fin 2) : (ports f D.time out (FSSharedRoutes.state ROM.empty) i).time ≤ 1000000*X^2 ∧
      Fintype.card (ports f D.time out (FSSharedRoutes.state ROM.empty) i).State≤1000000*X^2 := by
    cases tag : (f i).channel with
    | none =>
      simpa only [ports,tag] using RedJointCost.local_bound (carrier B) 0 (pad f) (headM f i) (bc i).2.2.1
        D.time (space B) X false hX hn ht hV ((bc i).1.trans hB)
    | some op =>
      simpa only [ports,tag] using RedJointCost.exchange (carrier B) op (pad f) (headM f i) (tailM f i)
        (bc i).2.2.1 (bc i).2.2.2 D.time out (space B) X false hX hn ht hV ((bc i).1.trans hB) ((bc i).2.1.trans hB)
  have pow := powers f X (fun i => ⟨(bc i).1.trans hB,(bc i).2.1.trans hB⟩)
  have times := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at times
  have two : 2*X≤Y := by unfold Y;omega
  have sum : clock f D.time out (FSSharedRoutes.state ROM.empty) ≤ 1000000*Y^2 := by
    apply times.trans
    have rhs := Nat.pow_le_pow_left two 2
    nlinarith
  have fac := RedJointCost.factorFor_le (ports f D.time out (FSSharedRoutes.state ROM.empty)) (clock f D.time out (FSSharedRoutes.state ROM.empty)) B Y (by omega)
    (pow.trans (by unfold Y;omega)) (fun i => (h i).2.trans (by gcongr)) sum (by omega)
  have initLen : (FSSharedRoutes.state ROM.empty).length=3 := rfl
  apply (ROMStatefulDriver.cost f D out (FSSharedRoutes.state ROM.empty)).trans
  apply Nat.mul_le_mul_right
  rw [initLen]
  apply Nat.mul_le_mul_right
  have one : 1≤InlineFwd.wsFactor 0 := by decide
  have small := (Nat.le_mul_of_pos_right _ one).trans fac
  change InlineFwd.fwdFactor0 (ports f D.time out (FSSharedRoutes.state ROM.empty)) (clock f D.time out (FSSharedRoutes.state ROM.empty)) B 3 ≤ RedJointCost.factorFor 2 0*Y^20+6
  rw [show InlineFwd.fwdFactor0 (ports f D.time out (FSSharedRoutes.state ROM.empty)) (clock f D.time out (FSSharedRoutes.state ROM.empty)) B 3 = InlineFwd.fwdFactor0 (ports f D.time out (FSSharedRoutes.state ROM.empty)) (clock f D.time out (FSSharedRoutes.state ROM.empty)) B 0+6 by unfold InlineFwd.fwdFactor0; omega]
  exact Nat.add_le_add_right small 6

end Foundations.FSSharedClock
