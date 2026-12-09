import Definitions.Def_Foundations_IDRelayTape
import Definitions.Def_Foundations_SchnorrIDC_SimCost

/-! # Description and clock costs of the generic direct-game relay
The simulator and eavesdropper are input machines. The exponent of the cost
bound is independent of their descriptions and of both interface widths. -/
set_option maxHeartbeats 2000000
namespace Foundations.IDRelayCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM ElGamalM.ElG EtMR
open SchnorrIDR IDRelayTape InlineFwd

theorem local_states (M : Machine) (B : ℕ) :
    Fintype.card (IDRelayLocal.routine M B).State ≤ IDRelayLocal.prepare.size + machStates M + IDRelayLocal.finish.size := by
  unfold IDRelayLocal.routine
  rw [states_fwdF,Nat.card_sum,Nat.card_sum,natCard_prog,natCard_prog,natCard_machPhase]

def K := (405*(360*3^57*(400000+4)*(400000+250)+10000000)+3)*16

theorem factor (M : Machine) (T N L : ℕ) :
    fwdFactor0 (routines M T N L) (timeCap M T N L) L 1 * wsFactor 1 ≤ K*(M.cost+T+N+L+1)^6 := by
  let Y := M.cost+T+N+L+1
  let V := maxWidth T N
  let B := budget M T N L
  have hY : 1≤Y := by unfold Y;omega
  have hYY : Y≤Y^2 := by nlinarith
  have hM : M.cost≤Y := by unfold Y;omega
  have hv : V≤3*Y := by unfold V maxWidth Y;omega
  have hb : B≤6*Y := by have := M.time_le_cost;unfold B budget Y;omega
  have hN : N≤Y := by unfold Y;omega
  have hT : T≤Y := by unfold Y;omega
  have hL : L≤Y := by unfold Y;omega
  have h1 : pcount (fA T T L V)≤100*Y := by have := pcount_fA T T L V;omega
  have h2 (s : Bool) : pcount (fC s)≤100*Y := by have := pcount_fC s;omega
  have h3 : pcount (p4 V)≤100*Y := by have := pcount_p4 V;omega
  have h4 : pcount (Prog.nop (2 : Fin 42))≤100*Y := by have := pcount_nop42 (2:Fin 42);omega
  have h5 : pcount IDRelayLocal.prepare≤100*Y := by
    have : pcount IDRelayLocal.prepare≤100 := by decide
    omega
  have h6 : pcount IDRelayLocal.finish≤100*Y := by
    have : pcount IDRelayLocal.finish≤100 := by decide
    omega
  have lf : IDRelayLocal.prepare.LoopFree := ⟨trivial,trivial⟩
  have t1 := tbB (lf_fA T T L V) hY h1 hb
  have t2 := tbB (lf_fC true) hY (h2 true) hb
  have t2' := tbB (lf_fC false) hY (h2 false) hb
  have t3 := tbB (lf_p4 V) hY h3 hb
  have t4 := tbB lf_nop2 hY h4 hb
  have t5 := tbB lf hY h5 hb
  have t6 := tbB IDRelayLocal.lf_finish hY h6 hb
  have mt := (machTime_le M).trans (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left hM 2))
  have ms := (machStates_le M).trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hM 2))
  have tcap : timeCap M T N L + 2*L+42 ≤ 10000000*Y^2 := by
    unfold timeCap
    rw [Fin.sum_univ_five]
    change IDRelayLocal.clock M B + fTime T T T L V B true + fTime T T T L V B false +
      fTime T T T L V B false + iTime N V B + 2*L+42 ≤ _
    simp only [IDRelayLocal.clock,fTime,iTime,takeTime,queryTime]
    omega
  have s1 := sizeP (lf_fA T T L V) h1
  have s2 := sizeP (lf_fC true) (h2 true)
  have s2' := sizeP (lf_fC false) (h2 false)
  have s3 := sizeP (lf_p4 V) h3
  have s4 := sizeP lf_nop2 h4
  have s5 := sizeP lf h5
  have s6 := sizeP IDRelayLocal.lf_finish h6
  have sc (op : Fin 3) (sf : Bool) := card_fR M op T T T L V B sf
  have sl := local_states M B
  have si := card_iR M N V B
  have cap : 1+∑ o,(9 + (Fintype.card (routines M T N L o).State+1)) ≤ 400000*Y^2 := by
    rw [Fin.sum_univ_five]
    have c1 := sc 0 true
    have c2 := sc 1 false
    have c3 := sc 2 false
    change 1+ (9+(Fintype.card (IDRelayLocal.routine M B).State+1) +
      (9+(Fintype.card (fR M 0 T T T L V B true).State+1))+
      (9+(Fintype.card (fR M 1 T T T L V B false).State+1))+
      (9+(Fintype.card (fR M 2 T T T L V B false).State+1))+
      (9+(Fintype.card (iR M N V B).State+1))) ≤ _
    omega
  exact factor_le5 _ _ _ M.tapes Y 400000 10000000 (by simp [mTapes];ring) hY
    ((pow_tapes_le M).trans hM) ((tapes_le M).trans hM) cap tcap

theorem uniform : ∃ C d : ℕ, ∀ (M : Machine) N L (A : Machine 4),
    (wrapper M N L A).cost ≤ C*(M.cost+N+L+A.cost+1)^d := by
  refine ⟨K*4^6*41,8,?_⟩
  intro M N L A
  let X := M.cost+N+L+A.cost+1
  let A' := InSubmit.submit A N
  have hX : 1≤X := by unfold X;omega
  have ht : A'.time=2*N+3+A.time := rfl
  have ht' : M.cost+A'.time+N+L+1≤4*X := by have : A.time≤A.cost := Nat.le_add_right ..;unfold X;omega
  have hsub := InSubmit.cost_submit_le A N
  have hc : A'.cost≤41*X^2 := by
    apply hsub.trans
    apply (Nat.mul_le_mul (show InSubmit.subFactor N≤41*X by unfold InSubmit.subFactor X;omega)
      (show A.cost≤X by unfold X;omega)).trans_eq
    ring
  have h := InlineFwd.cost_fwdMachine_le (routines M A'.time N L) A' [false] (timeCap M A'.time N L) L
  calc
    (wrapper M N L A).cost ≤ _ := h
    _ ≤ (K*(4*X)^6)*(41*X^2) := Nat.mul_le_mul ((factor M A'.time N L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht' _))) hc
    _ = _ := by change _=K*4^6*41*X^8;ring

end Foundations.IDRelayCost
