import Definitions.Def_Foundations_NonceTerminalMachine

namespace Foundations.NonceTerminalCost
open SigabaNeo CSM NonceSealTape NonceTerminalLocal NonceTerminalRoutines NonceRouteWorkspace

noncomputable def budget (D R : ℕ) (F : Machine) :=
  let n := span D R F
  4*(nn (carrier 0)+4096*n)+4+2*glueBudget n+localBudget n F.cost+max R F.time

theorem cost (A : Machine 1) (D R : ℕ) (F : Machine) :
    (NonceTerminalMachine.machine A D R F).cost ≤ RedJointCost.factorFor 2 1*(budget D R F)^20 *
      ((F.time+29)*(2*(A.time+2)^2)*A.cost) := by
  let n := span D R F
  let C := carrier n
  let H := NonceTerminalMachine.handlers D R F
  let P := NonceTerminalWire.passM n
  let S := NonceTerminalWire.afterM n
  let X := localM n F
  let Y := budget D R F
  let B := space n F
  have hp : P.cost ≤ glueBudget n := NonceTerminalWire.pass_cost n
  have hs : S.cost ≤ glueBudget n := NonceTerminalWire.after_cost n
  have hx : X.cost ≤ localBudget n F.cost := local_cost n F
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : 4*nn C+4+P.cost+S.cost+X.cost=B := rfl
  have by' : B ≤ Y := by
    rw [← hB,he]
    change _ ≤ 4*(nn (carrier 0)+4096*n)+4+2*glueBudget n+localBudget n F.cost+max R F.time
    omega
  have hD : D≤n := by dsimp [n,span]; omega
  have hy : 1≤Y := by omega
  have h₁ := RedJointCost.exchange C (ops:=1) 0 (pad n F) P S (tp ..) (ta ..) D R B Y false
    hy (by omega) (by omega) by' (by omega) (by omega)
  have h₂ := RedJointCost.local_bound C 1 (pad n F) X (tl ..) D B Y false
    hy (by omega) (by omega) by' (by omega)
  have hk' (A : Machine) (h : A.cost≤Y) := (EtMR.pow_tapes_le A).trans h
  have hk : 3^(tapes n F)≤Y := by
    change 3^max P.tapes (max S.tapes X.tapes) ≤ Y
    have hu (a b : ℕ) (h : 3^a≤Y) (h' : 3^b≤Y) : 3^max a b≤Y := by
      rcases le_total a b with g|g
      · rwa [max_eq_right g]
      · rwa [max_eq_left g]
    exact hu _ _ (hk' P (by omega)) (hu _ _ (hk' S (by omega)) (hk' X (by omega)))
  have lim : max R F.time ≤ Y := by dsimp [Y,budget]; omega
  have hw := RedJointCost.factorFor_le H (max (pass D R F).time (terminal D R F).time) (max R F.time) Y hy hk
    (by intro o; by_cases e : o=0
        · simpa only [H,NonceTerminalMachine.handlers,e,ite_true] using (show Fintype.card (pass D R F).State ≤ _ from h₁.2)
        · simpa only [H,NonceTerminalMachine.handlers,e,ite_false] using (show Fintype.card (terminal D R F).State ≤ _ from h₂.2))
    (max_le h₁.1 h₂.1) lim
  have hv : (core A F).cost ≤ (F.time+29)*(2*(A.time+2)^2)*A.cost := by
    apply (OutQ.cost_outQuery_le ..).trans
    exact (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A)).trans_eq (by ring)
  exact (InlineFwd.cost_fwdMachine_le ..).trans (Nat.mul_le_mul hw hv)

end Foundations.NonceTerminalCost
