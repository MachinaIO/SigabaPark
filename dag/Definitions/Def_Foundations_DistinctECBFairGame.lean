import Definitions.Def_Foundations_DistinctECBSecurity
import Definitions.Def_Foundations_FairOracleChoice

namespace Foundations.DistinctECBFairGame
open SigabaNeo Cslib Turing DistinctECB.Game
abbrev W := List Bool
noncomputable abbrev D := DistinctECBChallenger.machine
noncomputable abbrev tapes (A : Machine 1) := Inline.nTapes A.tapes 1 (42+MRoutine.mTapes CTRR.Mc0)
noncomputable def raw (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) (b : Bool) :
    MultiTapePTM (tapes A) Bool (Fin (D s p L b A).states) (Fin 1) := (D s p L b A).machine
noncomputable def machine (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) :=
  FairOracleChoice.machine (raw s p L A) (fun b => (D s p L b A).time)
noncomputable def budget (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) :=
  FairOracleChoice.budget (tapes A) 1 (fun b => (D s p L b A).states) (fun b => (D s p L b A).time)

theorem observe (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) (dist : PMF (W → PMF W)) :
    SemanticGuess.outputBit (BlockCipher.bcExp p dist (machine s p L A)) =
    SemanticGuess.experiment (fun b => SemanticGuess.outputBit (BlockCipher.bcExp p dist (D s p L b A))) := by
  unfold BlockCipher.bcExp SemanticGuess.outputBit SemanticGuess.experiment
  rw [PMF.map_bind]
  simp only [machine,FairOracleChoice.law,PMF.map_bind,PMF.map_comp]
  rw [PMF.bind_comm]
  congr 1
  funext b
  congr 1
  funext f
  change ((D s p L b A).runWith _ _ ()).map _ = _
  simp [Function.comp_def]

private theorem parts (A : Machine 1) :
    A.states≤A.cost ∧ 3^A.tapes*3^1≤A.cost ∧ Machine.entryBits A.tapes A.states 1≤A.cost := by
  let m := 3^A.tapes*3^1
  let e := Machine.entryBits A.tapes A.states 1
  have hm : 0<m := by dsimp [m];positivity
  have he : 1≤e := by dsimp [e,Machine.entryBits];omega
  have hs := A.one_le_states'
  have bound : A.states*m*e≤A.cost := by
    have desc : A.descLen=6*(A.states*m*e) := by unfold Machine.descLen;dsimp [m,e];ring
    rw [Machine.cost,desc];omega
  have last := Nat.le_mul_of_pos_right (A.states*m) he
  exact ⟨((Nat.le_mul_of_pos_right A.states hm).trans last).trans bound,
    ((Nat.le_mul_of_pos_left m hs).trans last).trans bound,
    (Nat.le_mul_of_pos_left e (Nat.mul_pos hs hm)).trans bound⟩

def allowance (F G c : ℕ) := 340*(max F G*c+1)^5

theorem uniform_cost (s : ℕ) (p : BlockCipher.Params) (L : ℕ) (A : Machine 1) :
    budget s p L A ≤ allowance (DistinctECBChallenger.factor s p L false)
      (DistinctECBChallenger.factor s p L true) A.cost := by
  let d := fun b => D s p L b A
  let f := fun b => DistinctECBChallenger.factor s p L b
  let x := max (f false) (f true)*A.cost+1
  have pos : 1≤x := by dsimp [x];omega
  have bd (b : Bool) : (d b).cost+1≤x := by
    apply Nat.add_le_add_right
    exact (DistinctECBChallenger.cost ..).trans (Nat.mul_le_mul_right _ (by cases b <;> simp [f]))
  have time (b : Bool) : (d b).time+1≤x := (Nat.add_le_add_right (show (d b).time≤(d b).cost by unfold Machine.cost;omega) _).trans (bd b)
  have n (b : Bool) : (d b).states+1≤x := (Nat.add_le_add_right (parts _).1 _).trans (bd b)
  let N := FairOracleChoice.states (fun b => (d b).states) (fun b => (d b).time)
  have hN : N≤7*x^2 := by
    dsimp only [N,FairOracleChoice.states]
    nlinarith [Nat.mul_le_mul (n true) (time true),Nat.mul_le_mul (n false) (time false),Nat.mul_le_mul pos pos]
  have tape : (d false).tapes=tapes A := rfl
  have hM := (parts (d false)).2.1
  have hE := (parts (d false)).2.2
  rw [tape] at hM hE
  have hM' : 3^tapes A*3^1≤x := hM.trans (by have := bd false;omega)
  have entry : Machine.entryBits (tapes A) N 1≤8*x^2 := by
    have hn : Nat.size N≤N := Nat.size_le.mpr Nat.lt_two_pow_self
    have := bd false
    unfold Machine.entryBits at *
    nlinarith [Nat.le_mul_of_pos_right x pos]
  change max (d false).time (d true).time + 2 + 6*N*3^tapes A*3^1*Machine.entryBits (tapes A) N 1 ≤ 340*x^5
  have hd := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hN) hM') entry
  have tm : max (d false).time (d true).time≤x := max_le (by have := time false;omega) (by have := time true;omega)
  have x5 : x≤x^5 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤5)
  calc
    _ ≤ x+2+6*(7*x^2)*x*(8*x^2) := by rw [Nat.mul_assoc (6*N) (3^tapes A) (3^1)];omega
    _ ≤ _ := by nlinarith
  
theorem exact_gap (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (A : Machine 1) :
    let B := machine s p L A
    B.cost=budget s p L A ∧
    |outputsOne (realExp s p I L false A)-outputsOne (realExp s p I L true A)|=2*|CBC.bcAdv p I B| := by
  intro B
  refine ⟨by simpa [B,machine,budget] using FairOracleChoice.cost (raw s p L A) (fun b => (D s p L b A).time),?_⟩
  let R := BlockCipher.realPerm p I
  let U := BlockCipher.idealPerm p
  have hr (b : Bool) := DistinctECBChallenger.game s p L b A hn R (by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨CBCI.eF p I k,(fun x hx => (hc k x (BitString.length_of_mem_support_uniformList hk) hx).1 _
      (by rw [CBCI.enc_eq_eF];simp)), funext (CBCI.enc_eq_eF p I k)⟩)
  have hu (b : Bool) := DistinctECBChallenger.game s p L b A hn U (by
    intro g hg
    obtain ⟨π,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨_,(fun x _ => PRF.funWord_length _),rfl⟩)
  let games := fun (dist : PMF (W → PMF W)) b => SemanticGuess.outputBit (BlockCipher.bcExp p dist (D s p L b A))
  have real (b : Bool) : ((games R b) true).toReal=outputsOne (realExp s p I L b A) := by
    dsimp only [games]
    rw [SemanticGuess.output_probability,hr,NonceChallengeSecurity.erase _ (fun _ => ()),real_eq]
  have ideal : games U false=games U true := by
    simp only [games,hu,U,ideal_eq,equal_ideal s p L A]
  have win (dist : PMF (W → PMF W)) : ((SemanticGuess.experiment (games dist)) true).toReal =
      outputsOne (BlockCipher.bcExp p dist B) := by
    rw [← SemanticGuess.output_probability,show B=machine s p L A from rfl,observe]
  have eq := SemanticGuess.advantage (games R)
  have half := SemanticGuess.advantage (games U)
  rw [ideal,sub_self,abs_zero,win] at half
  have h : outputsOne (BlockCipher.bcExp p U B)=1/2 := by
    have h0 : |outputsOne (BlockCipher.bcExp p U B)-1/2|=0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [real,real,win] at eq
  unfold CBC.bcAdv
  change _=2*|outputsOne (BlockCipher.bcExp p R B)-outputsOne (BlockCipher.bcExp p U B)|
  simpa only [h] using eq
end Foundations.DistinctECBFairGame
