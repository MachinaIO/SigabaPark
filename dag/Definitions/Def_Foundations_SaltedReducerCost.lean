import Definitions.Def_Foundations_SaltedHandlerCost

/-! # Uniform cost of the complete salted-signature adversary

The driver, both raw submachines, padded tape bank, two channel routines and
the inlined transition table are all charged. The constants precede the public
bounds, acceptable lengths, hash implementation and attacker. -/
set_option maxHeartbeats 1500000
namespace Foundations.SaltedReducerCost
open SigabaNeo MRoutine HashSignS GGMRoutine MerkleBounds SaltedSignatureReducer
open SaltedForwardMachine (width)
open SaltedHandlerCost (count clock states)
open Yao.AuthRedInstall (reserve)
open TDFExchange LinearSigma.Generic

def tapeCharge (a b : ℕ) := 3^45*(a*b)^2
def paddedCharge (a b : ℕ) := a+b+6*(a+b)*a*b*(4+4*(a+b)+(a+b))
def scale (a b T lim : ℕ) (lens : List ℕ) :=
  let N := a+lim+1
  let pc := count lens N lim
  let c := paddedCharge a b
  1+states T pc c+states T 45 c+clock T N pc (4*(a+T+lim+2)) c+
    clock T 0 45 (T+b+1) c+(4*(N+1)+b)+tapeCharge a b

theorem padded (M P : Machine) :
    (left M P).cost≤paddedCharge M.cost P.cost ∧ (right M P).cost≤paddedCharge M.cost P.cost := by
  let n := bank M P
  have ht : n≤M.cost+P.cost := Nat.add_le_add (tapes_le' M) (tapes_le' P)
  have hp : 3^n≤M.cost*P.cost := by unfold n bank;rw [pow_add];exact Nat.mul_le_mul (pow_tapes_le' M) (pow_tapes_le' P)
  have one (X : Machine) (h : X.tapes≤n) (hx : X.cost≤M.cost+P.cost) :
      (reserve X n h).cost≤paddedCharge M.cost P.cost := by
    have hs : X.states≤X.cost := by
      have hh : X.states≤X.descLen := by
        unfold Machine.descLen Machine.entryBits
        have h₁ := Nat.one_le_pow X.tapes 3 (by decide)
        simp only [pow_zero,mul_one];nlinarith [Nat.zero_le (6*X.states*3^X.tapes)]
      unfold Machine.cost;omega
    have hsize := MLoop.size_le_self X.states
    change X.time+6*X.states*3^n*3^0*(4+4*n+4*0+Nat.size 0+Nat.size X.states)≤_
    simp only [pow_zero,mul_one,mul_zero,add_zero,Nat.size_zero]
    unfold paddedCharge
    rw [mul_assoc (6*_) M.cost P.cost]
    exact Nat.add_le_add ((time_le_cost' X).trans hx) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hs.trans hx)) hp) (by omega))
  exact ⟨one M _ (Nat.le_add_right ..),one P _ (Nat.le_add_left ..)⟩

theorem aggregate (A : Machine 1) (M P : Machine) (lens : List ℕ) (lim : ℕ) :
    (machine A M P lens lim).cost ≤
      factK 2 1 1*(scale M.cost P.cost (driver A P).time lim lens)^20*(driver A P).cost := by
  let T := (driver A P).time
  let N := width (left M P) lim
  let H := handlers M P lens T lim
  let c := paddedCharge M.cost P.cost
  let pc := count lens (M.cost+lim+1) lim
  let Y := scale M.cost P.cost T lim lens
  have hM := time_le_cost' M
  have hP := time_le_cost' P
  have ⟨hL,hR⟩ := padded M P
  have hn : N≤M.cost+lim+1 := by change M.time+lim+1≤_;omega
  have hc : count lens N lim≤pc := by unfold pc count;omega
  have hh := SaltedHandlerCost.forward (left M P) lens T lim
  have pp := SaltedHandlerCost.post (right M P) T
  have ss : ∑ o,Fintype.card (H o).State ≤ states T pc c + states T 45 c := by
    rw [Fin.sum_univ_two]
    exact Nat.add_le_add (hh.1.trans (by unfold states;gcongr)) (pp.1.trans (by unfold states;gcongr))
  have tt : ∑ o,(H o).time ≤ clock T (M.cost+lim+1) pc (4*(M.cost+T+lim+2)) c + clock T 0 45 (T+P.cost+1) c := by
    rw [Fin.sum_univ_two]
    apply Nat.add_le_add (hh.2.trans _) (pp.2.trans _)
    · change clock T N (count lens N lim) (4*(M.time+T+lim+2)) _ ≤ _
      unfold clock;gcongr
    · change clock T 0 45 (T+P.time+1) _ ≤ _
      unfold clock;gcongr
  have powT : 3^(42+mTapes (left M P)) ≤ tapeCharge M.cost P.cost := by
    have he : 42+mTapes (left M P)=45+2*(M.tapes+P.tapes) := by change 42+(M.tapes+P.tapes+(M.tapes+P.tapes)+1+2)=_;omega
    rw [he,pow_add,pow_mul',pow_add];unfold tapeCharge;gcongr
    · exact pow_tapes_le' _
    · exact pow_tapes_le' _
  have ye : Y = 1+states T pc c+states T 45 c+clock T (M.cost+lim+1) pc (4*(M.cost+T+lim+2)) c+
      clock T 0 45 (T+P.cost+1) c+(4*(M.cost+lim+1+1)+P.cost)+tapeCharge M.cost P.cost := rfl
  have hy : 1≤Y := by omega
  have hy4 : Y≤1*Y^4 := by simpa using (Nat.pow_le_pow_right hy (by decide : 1≤4))
  have bound := factor_gen H (∑ o,(H o).time) (4*(width M lim+1)+P.time) 0 1 Y hy
    (le_trans (by omega) hy4) (le_trans (by omega) hy4)
    (le_trans (by unfold width;omega) hy4) (by decide) ((powT.trans (by omega)).trans hy4)
  exact (InlineFwd.cost_fwdMachine_le H (driver A P) [] _ _).trans (Nat.mul_le_mul_right _ bound)

end Foundations.SaltedReducerCost
