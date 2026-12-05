import Definitions.Def_Foundations_SigChallengeIDPublicMachine
import Definitions.Def_Foundations_HashSign_SCostR
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform local and inliner costs for the one-signing-channel public-verifier adapter -/
namespace Foundations.SigChallengeIDPublicCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine HashSignS EtMR ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDPublicMachine (capacity family driver)
open MerkleBounds

def count (pw : W) (skip V T L c : ℕ) := 100*(pw.length+skip+V+T+L+c+3)
def unitBound (C : ℕ) := 1000*(C+1)^2

theorem local_bounds (M : Machine) (pw : W) (skip V T L : ℕ) (i : Fin 3) :
    let H := family M pw skip V T L i
    let C := count pw skip V T L M.cost
    H.time≤unitBound C ∧ Fintype.card H.State≤unitBound C := by
  intro H C
  let K := capacity pw V
  have m : M.time≤M.cost := by unfold Machine.cost;omega
  have cm : M.cost≤C := by dsimp [C,count];omega
  have cT : T≤C := by dsimp [C,count];omega
  have sq := Nat.pow_le_pow_left cm 2
  have cap : SigChallengeIDPublicSign.budget T L K≤C := by simp [C,count,K,capacity,SigChallengeIDPublicSign.budget];omega
  have cV : SigChallengeIDPublicPort.space T K M.time≤C := by simp [SigChallengeIDPublicPort.space,C,count,K,capacity];omega
  have cmp (a v : ℕ) (ha : a≤C) (hv : v≤C) : a*(2*(v+a)+5)≤C*(4*C+5) :=
    Nat.mul_le_mul ha (by omega)
  fin_cases i
  · let P := SigChallengeIDPublicSign.stage T L
    let F := SigChallengeIDPublicSign.clean
    have lp : P.LoopFree := ⟨lf_frmN ..,DHM.lf_emitW ..⟩
    have lf : F.LoopFree := ⟨trivial,trivial,trivial⟩
    have pc : P.pcount≤C := by simp [P,SigChallengeIDPublicSign.stage,pcount,pcount_frmN,DHM.pcount_emitW,unary,C,count];omega
    have fc : F.pcount≤C := by change 3≤_;dsimp [C,count];omega
    have bt (X : Prog 42) (hx : X.LoopFree) (hc : X.pcount≤C) :=
      (timeBoundT_le_pcount X hx (fun _ => SigChallengeIDPublicSign.budget T L K) (fun _ => le_refl _)).trans (cmp _ _ hc cap)
    have p := bt P lp pc
    have f := bt F lf fc
    have zp := (DHM.size_le_of_loopFree lp).trans (Nat.mul_le_mul_left 60 pc)
    have zf := (DHM.size_le_of_loopFree lf).trans (Nat.mul_le_mul_left 60 fc)
    have l : L≤C := by dsimp [C,count];omega
    constructor
    · change takeTime T+(P.timeBoundT _+(queryTime T L+F.timeBoundT _))≤_
      unfold takeTime queryTime unitBound;nlinarith
    · change Fintype.card (SigChallengeIDPublicSign.routine M T L K).State≤_
      rw [SigChallengeIDPublicSign.routine,SigChallengeIDPublicSign.engine,states_fwdF,
        Nat.card_sum,natCard_takePhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,natCard_prog]
      change 2*T+10+(P.size+(12+F.size))≤_;unfold unitBound;nlinarith
  · have lp : (SigChallengeIDPublicPort.into T).LoopFree := ⟨trivial,loopFree_appendP ..⟩
    have lf : SigChallengeIDPublicPort.fromOut.LoopFree := ⟨DHM.lf_emitW ..,trivial,lf_keepP _⟩
    have p : (SigChallengeIDPublicPort.into T).pcount≤C := by simp [SigChallengeIDPublicPort.into,pcount,pcount_appendP,C,count];omega
    have f : SigChallengeIDPublicPort.fromOut.pcount≤C := by
      have := pcount_keepP ([1,2]:List (Fin 42));simp [SigChallengeIDPublicPort.fromOut,pcount,DHM.pcount_emitW,C,count];omega
    have h := gR_bounds M M le_rfl T 0 _ _ _ (SigChallengeIDPublicPort.space T K M.time) C lp lf lf_nop2 p f
      (by rw [pcount_nop42];dsimp [C,count];omega) (by dsimp [C,count];omega)
    have pc := cmp C _ le_rfl cV
    exact ⟨h.2.trans (by unfold unitBound;nlinarith),h.1.trans (by unfold unitBound;nlinarith)⟩
  · let P := SigChallengeIDPublicMachine.setup pw skip V
    have h := ThresholdPaddedPort.resources 1 M T (T+K) P (SigChallengeIDPublicMachine.flags ..).1
    have cnt : P.pcount+3≤C := by simp [P,SigChallengeIDPublicMachine.setup,pcount,pcount_dropL,DHM.pcount_emitW,pcount_appendP,C,count];omega
    have kt : T+K≤C := by simp [K,capacity,C,count];omega
    have c := cmp (P.pcount+3) (T+K) cnt kt
    exact ⟨h.1.trans (by unfold takeTime unitBound;nlinarith),h.2.trans (by unfold unitBound;nlinarith)⟩

theorem cost (M : Machine) (pw : W) (skip V L : ℕ) (A : Machine 2) :
    let D := driver A V
    let C := count pw skip V D.time L M.cost
    let Y := 2+L+6*unitBound C+3^45*M.cost^2
    (SigChallengeIDPublicMachine.machine M pw skip V L A).cost ≤
      HashSignS.factK 3 1 1*Y^20*((2*V+39)*(2*(A.time+2)^2*A.cost)) := by
  intro D C Y
  let H := family M pw skip V D.time L
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (local_bounds M pw skip V D.time L i).1)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (local_bounds M pw skip V D.time L i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht hs
  have z : 3^(42+mTapes M)≤3^45*M.cost^2 := by
    have eq : 42+mTapes M=45+M.tapes*2 := by unfold mTapes;omega
    rw [eq,pow_add,pow_mul];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (GGMRoutine.pow_tapes_le' M) 2)
  have hy : 1≤Y := by dsimp [Y];omega
  have big : Y≤1*Y^4 := by simpa using Nat.pow_le_pow_right hy (by decide : 1≤4)
  have f := factor_gen H _ (L+1) 0 1 Y hy
    ((show _≤Y by dsimp [H,Y,C];omega).trans big)
    ((show (∑ i,(H i).time)≤Y by dsimp [H,Y,C];omega).trans big)
    ((show L+1≤Y by dsimp [Y];omega).trans big) (by decide) (z.trans ((by dsimp [Y];omega : 3^45*M.cost^2≤Y).trans big))
  have d := (InSubmit.cost_submit_le (ThresholdOracleClock.machine A) V).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))
  exact (InlineFwd.cost_fwdMachine_le H D [] _ _).trans (Nat.mul_le_mul f d)
end Foundations.SigChallengeIDPublicCost
