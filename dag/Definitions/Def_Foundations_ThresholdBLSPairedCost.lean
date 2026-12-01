import Definitions.Def_Foundations_ThresholdBLSPairedHost
import Definitions.Def_Foundations_HashSign_SCostKit
import Definitions.Def_Foundations_CramerShoup_RedJointCost

/-! Uniform time and description cost of the physical two-call BLS adapter. -/
namespace Foundations.ThresholdBLSPairedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR CSM ElGamalM GGMHM
open SigChallengeIDPublicSign (stage clean budget)
open ThresholdBLSDoublePort (keep finish)
open ThresholdBLSPairedHost (ports work clock cap machine)
def size (T L : ℕ) := T+L+1

theorem progs (T L : ℕ) :
    (stage T L).pcount≤50*size T L ∧ (finish L).pcount≤50*size T L ∧
    keep.pcount≤50*size T L ∧ clean.pcount≤50*size T L := by
  simp [stage,finish,keep,clean,pcount,pcount_frmL,pcount_frmN,DHM.pcount_emitW,unary,size]
  omega

theorem use_time (T L : ℕ) (p : Prog 42) (lf : p.LoopFree) (count : p.pcount≤50*size T L) :
    p.timeBoundT (fun _ => budget T L 0)≤10000*(size T L)^2 := by
  apply (timeBoundT_le_pcount p lf _ (fun _ => le_rfl)).trans
  have bound : budget T L 0≤4*size T L := by unfold budget size;omega
  have pos : 1≤size T L := by unfold size;omega
  calc
    _ ≤ (50*size T L)*(2*(4*size T L+50*size T L)+5) := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (size T L) pos]

theorem routines (T L : ℕ) (o : Fin 2) : (ports T L o).time≤50000*(size T L)^2 ∧
    Fintype.card (ports T L o).State≤50000*(size T L)^2 := by
  have h := progs T L
  have stageLF : (stage T L).LoopFree := ⟨lf_frmN ..,DHM.lf_emitW ..⟩
  have finishLF : (finish L).LoopFree := ⟨lf_frmL ..,trivial⟩
  have cleanLF : clean.LoopFree := ⟨trivial,trivial,trivial⟩
  have keepLF : keep.LoopFree := ⟨trivial,trivial⟩
  have a := use_time T L _ stageLF h.1
  have b := use_time T L _ finishLF h.2.1
  have c := use_time T L _ keepLF h.2.2.1
  have e := use_time T L _ cleanLF h.2.2.2
  have sa := (DHM.size_le_of_loopFree stageLF).trans (Nat.mul_le_mul_left _ h.1)
  have sb := (DHM.size_le_of_loopFree finishLF).trans (Nat.mul_le_mul_left _ h.2.1)
  have sc := (DHM.size_le_of_loopFree keepLF).trans (Nat.mul_le_mul_left _ h.2.2.1)
  have se := (DHM.size_le_of_loopFree cleanLF).trans (Nat.mul_le_mul_left _ h.2.2.2)
  have lin : size T L≤(size T L)^2 := Nat.le_self_pow (by decide) _
  have Tle : T≤size T L := by unfold size;omega
  have Lle : L≤size T L := by unfold size;omega
  have pos : 1≤size T L := by unfold size;omega
  fin_cases o
  · constructor
    · change ThresholdBLSDoublePort.clock T L 0≤_
      unfold ThresholdBLSDoublePort.clock takeTime queryTime
      dsimp only
      omega
    · change Fintype.card (ThresholdBLSDoublePort.routine work T L 0).State≤_
      rw [ThresholdBLSDoublePort.routine,ThresholdBLSDoublePort.engine,states_fwdF,Nat.card_sum,natCard_takePhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,natCard_prog]
      omega
  · constructor
    · change SigChallengeIDPublicSign.clock T L 0≤_
      unfold SigChallengeIDPublicSign.clock takeTime queryTime
      dsimp only
      omega
    · change Fintype.card (ThresholdBLSHashPort.routine work T L 0).State≤_
      rw [ThresholdBLSHashPort.routine,ThresholdBLSHashPort.engine,states_fwdF,Nat.card_sum,natCard_takePhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_queryPhase,natCard_prog]
      omega

noncomputable def K := 100000+3^(42+mTapes work)

theorem uniform : ∃ C d : ℕ,∀ (A : Machine 2) (L : ℕ),
    (machine A L).cost ≤ C*(A.cost+L+1)^d := by
  refine ⟨HashSignS.factK 2 2 K,21,?_⟩
  intro A L
  let Y := A.cost+L+1
  have pos : 1≤Y := by dsimp [Y];omega
  have sy : size A.time L≤Y := by
    have atime : A.time≤A.cost := by unfold Machine.cost;omega
    unfold size Y;omega
  have y4 : Y^2≤Y^4 := Nat.pow_le_pow_right pos (by decide)
  have y1 : Y≤Y^4 := (Nat.le_self_pow (by decide : 2≠0) Y).trans y4
  have h := fun o => routines A.time L o
  have times := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  have states := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at times states
  have room : 2*(50000*(size A.time L)^2)≤K*Y^4 := by
    calc _ ≤ 100000*Y^2 := by rw [←Nat.mul_assoc];gcongr <;> omega
         _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right 100000 _) y4
  have fac := HashSignS.factor_gen (ports A.time L) (clock A.time L) (cap L) 0 K Y pos (states.trans room)
    (times.trans room) (by
      have hk : 6≤K := (show 6≤100000 by decide).trans (Nat.le_add_right 100000 _)
      have hl : cap L≤6*Y := by unfold ThresholdBLSPairedHost.cap Y;omega
      exact hl.trans (Nat.mul_le_mul hk y1)) (by omega) (by
        exact (show 3^(42+mTapes work)≤K from Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have raw := (InlineFwd.cost_fwdMachine_le (ports A.time L) A [] (clock A.time L) (cap L)).trans (Nat.mul_le_mul_right _ fac)
  calc (machine A L).cost ≤ HashSignS.factK 2 2 K * Y^20 * A.cost := raw
       _ ≤ HashSignS.factK 2 2 K * Y^20 * Y := by gcongr;dsimp [Y];omega
       _ = _ := by rw [pow_succ Y 20];ring

end Foundations.ThresholdBLSPairedCost
