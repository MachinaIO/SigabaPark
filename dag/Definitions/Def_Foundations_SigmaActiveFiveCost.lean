import Definitions.Def_Foundations_SigmaActiveFive

/-! A uniform description and clock bound for installing the two local
session handlers and forwarding the three impersonation operations. -/
set_option maxHeartbeats 300000
namespace Foundations.SigmaActiveFiveCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM ElGamalM.ElG EtMR
open SchnorrIDR IDRelayTape InlineFwd SigmaActiveFive CSM NonceRouteWorkspace
noncomputable def baseline (v : Parts) (T N L : ℕ) := space v T N L+T+N+L+v.start.cost+v.answer.cost+1
def coeff := (405*(360*3^57*(6000000+4)*(6000000+250)+6000000)+3)*16
theorem factor (v : Parts) (T N L : ℕ) :
    fwdFactor0 (ports v T N L) (clock v T N L) L 1 * wsFactor 1≤coeff*(baseline v T N L)^6 := by
  let Y := baseline v T N L
  let M := pad v
  let V := maxWidth T N
  let B := budget M T N L
  have pm : M.cost≤v.start.cost+v.answer.cost := by unfold M pad;split <;> omega
  have hY : 1≤Y := by unfold Y baseline;omega
  have sq : Y≤Y^2 := by nlinarith
  have hM : M.cost≤Y := by unfold Y baseline;omega
  have hT : T≤Y := by unfold Y baseline;omega
  have hN : N≤Y := by unfold Y baseline;omega
  have hL : L≤Y := by unfold Y baseline;omega
  have hv : V≤3*Y := by unfold V maxWidth Y baseline;omega
  have hb : B≤8*Y := by have := M.time_le_cost;unfold B budget Y baseline;omega
  have h1 : pcount (fA T T L V)≤100*Y := by have := pcount_fA T T L V;omega
  have h2 (s : Bool) : pcount (fC s)≤100*Y := by have := pcount_fC s;omega
  have h4 : pcount (Prog.nop (2 : Fin 42))≤100*Y := by have := pcount_nop42 (2:Fin 42);omega
  have t1 := tbB (lf_fA T T L V) hY h1 hb
  have ft (s : Bool) : fTime T T T L V B s≤1000000*Y^2 := by
    have t2 := tbB (lf_fC s) hY (h2 s) hb
    have t4 := tbB lf_nop2 hY h4 hb
    simp only [fTime,takeTime,queryTime];omega
  have fs (i : Fin 3) (s : Bool) : Fintype.card (fR M i T T T L V B s).State≤1000000*Y^2 := by
    have := card_fR M i T T T L V B s
    have := sizeP (lf_fA T T L V) h1
    have := sizeP (lf_fC s) (h2 s)
    have := sizeP lf_nop2 h4
    omega
  have loc (i : Fin 2) := RedJointCost.local_bound (C T N L) 3 M (v.get i) (fits v i) T (space v T N L) Y false hY
    (by unfold Y baseline space;omega) hT (by unfold Y baseline;omega)
    (by fin_cases i <;> simp [Parts.get,Y,baseline] <;> omega)
  have time : clock v T N L+2*L+42≤6000000*Y^2 := by
    rw [clock,Fin.sum_univ_five]
    change (localPort v T N L 0).time+(localPort v T N L 1).time+fTime T T T L V B true+
      fTime T T T L V B false+fTime T T T L V B false+2*L+42≤_
    have a : (localPort v T N L 0).time≤1000000*Y^2 := (loc 0).1
    have b : (localPort v T N L 1).time≤1000000*Y^2 := (loc 1).1
    have := ft true;have := ft false;omega
  have states : 1+∑ i,(9+(Fintype.card (ports v T N L i).State+1))≤6000000*Y^2 := by
    rw [Fin.sum_univ_five]
    have a : Fintype.card (localPort v T N L 0).State≤1000000*Y^2 := (loc 0).2
    have b : Fintype.card (localPort v T N L 1).State≤1000000*Y^2 := (loc 1).2
    have := fs 0 true;have := fs 1 false;have := fs 2 false
    change 1+(9+(Fintype.card (localPort v T N L 0).State+1)+(9+(Fintype.card (localPort v T N L 1).State+1))+
      (9+(Fintype.card (fR M 0 T T T L V B true).State+1))+(9+(Fintype.card (fR M 1 T T T L V B false).State+1))+
      (9+(Fintype.card (fR M 2 T T T L V B false).State+1)))≤_
    omega
  exact factor_le5 _ _ _ M.tapes Y 6000000 6000000 (by simp [mTapes];ring) hY
    ((pow_tapes_le M).trans hM) ((tapes_le M).trans hM) states time

private theorem rearrange (a b x : ℕ) : a*(b*x)^6*x=a*b^6*x^7 := by ring

theorem uniform : ∃ K d : ℕ,∀ (v : Parts) N L (A : Machine 5) (b : Bool),
    (machine v N L A (b,[])).cost≤K*(v.start.cost+v.answer.cost+N+L+A.cost+1)^d := by
  let c := 4*nn (carrier 0)+100000
  refine ⟨coeff*c^6,7,?_⟩
  intro v N L A b
  let X := v.start.cost+v.answer.cost+N+L+A.cost+1
  have t : A.time≤A.cost := Nat.le_add_right ..
  have bot : baseline v A.time N L≤c*X := by
    unfold baseline space C span
    rw [width_eq]
    unfold c X
    have pos : 1≤v.start.cost+v.answer.cost+N+L+A.cost+1 := by omega
    rw [Nat.add_mul]
    have cc := Nat.mul_le_mul_left (4*nn (carrier 0)) pos
    rw [Nat.mul_one] at cc
    omega
  have e := InlineFwd.cost_fwdMachine_le (ports v A.time N L) A (enc (b,[])) (clock v A.time N L) L
  apply e.trans
  calc _ ≤ (coeff*(baseline v A.time N L)^6)*A.cost := Nat.mul_le_mul_right _ (factor v _ _ _)
       _ ≤ (coeff*(c*X)^6)*X := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bot 6)) (by unfold X;omega)
       _ = _ := rearrange coeff c X
end Foundations.SigmaActiveFiveCost
