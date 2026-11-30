import Definitions.Def_Foundations_NonceRouteMachine

namespace Foundations.NonceRouteCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM ElGamalM NonceRouteCheck NonceRouteMachine

theorem last_count (B k : ℕ) : (last B k).pcount=(k+1)*(8*B+3) := by
  induction k with
  | zero => simp [last,pcount,pcount_rdN]; omega
  | succ k ih => simp only [last,pcount,pcount_rdN,ih]; ring

def bound (p : AEAD.Params) (priv : Bool) (T : ℕ) :=
  8*(capacity p T+1)+8*(T+1)+NonceRouteGrammar.weight (NonceRouteGrammar.shapes p priv)+
    4*(8*(T+1)+3)+2*T*(8*(p.nonceLen+1)+8)+32

theorem count (p : AEAD.Params) (priv : Bool) (T : ℕ) :
    (program p priv T).pcount ≤ bound p priv T := by
  have h := NonceRouteGrammar.scan_count (NonceRouteGrammar.shapes p priv)
  have hr := RejectionCPA.room_count T (p.nonceLen+1)
  have hk : k priv+1 ≤ 4 := by cases priv <;> decide
  have hh := Nat.mul_le_mul_right (8*(T+1)+3) hk
  have ha := Nat.mul_le_mul_left T (show 8*(p.nonceLen+1)+6 ≤ 8*(p.nonceLen+1)+8 by omega)
  simp only [program,core,check,fresh,NonceRouteCheck.flip,pcount,Prog.nop,pcount_rdN,last_count,
    PKE.HybridRelay.scan_count,pcount_putW] at *
  unfold bound
  simp only [List.length_cons,List.length_nil]
  rw [show 2*T*(8*(p.nonceLen+1)+8) = 2*(T*(8*(p.nonceLen+1)+8)) by ring]
  omega

def budget (p : AEAD.Params) (priv : Bool) (T : ℕ) := (9+6*3^6*64*100)*(inputCap p T+bound p priv T+1)^2

theorem cost (p : AEAD.Params) (priv : Bool) (T : ℕ) : (machine p priv T).cost ≤ budget p priv T := by
  let P := program p priv T
  let n := inputCap p T
  let c := P.pcount
  let X := n+bound p priv T+1
  have hc : c ≤ bound p priv T := count .. 
  have hl : P.LoopFree := (shapes_prog ..).1
  have hs : P.size ≤ 60*c := ElGamalE.size_le_pcount _ hl
  have hz : Nat.size (P.size+4) ≤ P.size+4 := GGMRoutine.size_le_self'' _
  have hX : 1 ≤ X := by dsimp [X]; omega
  have h1 : P.size+4 ≤ 64*X := by dsimp [X]; omega
  have h2 : 4+4*6+(P.size+4).size ≤ 100*X := by dsimp [X]; omega
  have h3 : XProg.totalTimeT (.prog P) 0 4 n ≤ 9*X^2 := by
    have hh := Kit.totalTimeT_le (p:=.prog P) (n:=n) (T:=c*(2*(n+c)+5)) (M':=n+c)
      (Kit.xubp_prog (fun ℓ hℓ => ⟨timeBoundT_le_pcount P hl ℓ hℓ,lenBoundT_le_pcount P hl ℓ hℓ⟩)) 0 4
    have hm := Nat.mul_le_mul (show c≤X by dsimp [X]; omega) (show 2*(n+c)+5≤5*X by dsimp [X]; omega)
    have hx : X≤X^2 := by nlinarith
    have hnx : n+c+1≤X := by dsimp [X]; omega
    nlinarith
  have h4 := Nat.mul_le_mul h1 h2
  change (Kit.machineC (.prog P) 0 4 _).cost ≤ (9+6*3^6*64*100)*X^2
  rw [Kit.cost_machineC]
  change XProg.totalTimeT (.prog P) 0 4 n + 6*(P.size+4)*3^6*3^0*Machine.entryBits 6 (P.size+4) 0 ≤ _
  unfold Machine.entryBits
  simp only [pow_zero,mul_one,mul_zero,add_zero,Nat.size_zero]
  nlinarith

end Foundations.NonceRouteCost
