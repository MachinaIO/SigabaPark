import Definitions.Def_Foundations_MACChallengeIDCachedGame
import Definitions.Def_Foundations_SigChallengeIDHostCertificate

/-! # Public cost bound for the MAC adapter wrapping the full session host -/
namespace Foundations.MACChallengeIDCachedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM ElGamalM
open MACChallengeIDCachedMachine (machine ports budget)
open MACChallengeIDOraclePackets (wire recordP checked)
open MACChallengeIDCachedOracle (signing verifying cap finish)

def count (T L cut : ℕ) :=
  100*(T+L+cut+budget T L+4)+T*(8*(2*(T+L)+3)+8)
def bound (T L cut : ℕ) :=
  let C := count T L cut
  let V := cap T (L+1) (budget T L)
  2*RejectionForward.work C V + queryTime T (L+1) + RejectionForward.work 1 V + 120*C + 80

theorem local_bound (T L cut : ℕ) (i : Fin 2) :
    (ports T L cut i).time≤bound T L cut ∧ Fintype.card (ports T L cut i).State≤bound T L cut := by
  let C := count T L cut
  let V := cap T (L+1) (budget T L)
  have sz₁ : (wire T L).pcount≤C := by simp [C,count,wire,pcount,pcount_frmN,DHM.pcount_emitW,unary];omega
  have sz₂ : (recordP T L (budget T L)).pcount≤C := by simp [C,count,recordP,pcount,pcount_frmN,pcount_appendP];omega
  have sz₃ : (checked T (2*(T+L)+3) T cut).pcount≤C := by
    simp [C,count,checked,wire,pcount,pcount_dropL,pcount_frmN,DHM.pcount_emitW,unary,
      (SigChallengeIDHostFamily.mapped ..).2,RejectionTape.count];omega
  have sz₄ : finish.pcount≤C := by simp [finish,Prog.nop,pcount,C,count];omega
  have hh (op : Fin 2) (P F : Prog 24) (l v : ℕ) (pl : P.LoopFree) (fl : F.LoopFree)
      (hp : P.pcount≤C) (hf : F.pcount≤C) (hl : l≤L+1) (hv : v≤V) :
      let H := SigChallengeIDOptionalQuery.routine op P F T l v
      H.time≤bound T L cut ∧ Fintype.card H.State≤bound T L cut := by
    intro H
    have work {a b : ℕ} (h : a≤b) : RejectionForward.work a v≤RejectionForward.work b V := by
      unfold RejectionForward.work;gcongr
    have a := work hp
    have b := work hf
    have c := work (le_refl 1)
    have t : queryTime T l≤queryTime T (L+1) := by unfold queryTime;omega
    constructor
    · change RejectionForward.work P.pcount v+(max (queryTime T l) (RejectionForward.work 1 v)+1)+RejectionForward.work F.pcount v≤_
      change _≤2*RejectionForward.work C V+queryTime T (L+1)+RejectionForward.work 1 V+120*C+80
      omega
    · dsimp only [H];rw [SigChallengeIDResponseCost.states]
      have := DHM.size_le_of_loopFree pl
      have := DHM.size_le_of_loopFree fl
      have small := DHM.size_le_of_loopFree (show (Prog.nop (20:Fin 24)).LoopFree from trivial)
      change (Prog.nop (20:Fin 24)).size≤60*1 at small
      change _≤2*RejectionForward.work C V+queryTime T (L+1)+RejectionForward.work 1 V+120*C+80
      omega
  have f := MACChallengeIDCachedOracle.flags T L (budget T L) (2*(T+L)+3) T cut
  fin_cases i
  · exact hh _ _ _ _ _ f.1.1 f.2.1.1 sz₁ sz₂ (by omega) (by simp [V,cap])
  · exact hh _ _ _ _ _ f.2.2.1.1 f.2.2.2.1 sz₃ sz₄ (by omega) (by simp [V,cap])

theorem cost (A : Machine 2) (L cut : ℕ) :
    (machine A L cut).cost≤HashSignS.factK 2 2 (3^21+1)*(L+2+4*bound A.time L cut)^20*A.cost := by
  let H := ports A.time L cut
  let Y := L+2+4*bound A.time L cut
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (local_bound A.time L cut i).1)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (local_bound A.time L cut i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht hs
  have hy : 1≤Y := by dsimp [Y];omega
  have big : Y≤(3^21+1)*Y^4 := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have factor := HashSignS.factor_gen H _ (L+1) 0 (3^21+1) Y hy
    ((show _≤Y by dsimp [H,Y];omega).trans big)
    ((show (∑ i,(H i).time)≤Y by dsimp [H,Y];omega).trans big)
    ((show L+1≤Y by dsimp [Y];omega).trans big) (by omega)
    (by have := Nat.one_le_pow 4 Y hy;nlinarith)
  exact (InlineFwd.cost_fwdMachine_le H A [] _ _).trans (Nat.mul_le_mul_right _ factor)

end Foundations.MACChallengeIDCachedCost
