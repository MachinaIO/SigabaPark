import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_ThresholdSigningJobs

/-! Run the verifier on the public proof packet and retain that exact packet
next to its decision in the output. The witness never enters this adapter. -/
namespace Foundations.ThresholdDKGProofReceipt
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM ElGamalM
def duplicate (n : ℕ) : Prog 42 := .prim (.copy 1 0) ⨾ frmL 41 n [1,0]
theorem shape (n : ℕ) : (duplicate n).LoopFree ∧ (duplicate n).CoinFree :=
  ⟨⟨trivial,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq rfl (cf_frmL ..)⟩
noncomputable def copyM (n : ℕ) := boundedM (duplicate n) n
theorem copy_run (n : ℕ) (u : List Bool) (h : u.length≤n) :
    (copyM n).run u=PMF.pure (encodeTuple [u,u]) := by
  rw [copyM,run_boundedM _ (shape n).1 (shape n).2,List.take_of_length_le (by omega)]
  simp only [duplicate,run_seq,run_prim,Prim.apply]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl <;> simpa [inputStore] using h)]
  simp [inputStore]
theorem copy_cost (n : ℕ) : (copyM n).cost ≤ (KM+6*3^42*65*241)*(20*(n+1))^2 := by
  apply (cost_boundedM_le _ (shape n).1 n).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [duplicate,pcount,pcount_frmL];omega
noncomputable def machine (M : Machine) (n : ℕ) := (copyM n).andThenLin (Carry.onFirst M (4*n+2))
theorem run (M : Machine) (n : ℕ) (u : List Bool) (h : u.length≤n) :
    (machine M n).run u=(M.run u).map (fun bit => encodeTuple [bit,u]) := by
  rw [machine,Machine.run_andThenLin,copy_run _ _ h,PMF.pure_bind]
  change (Carry.onFirst _ _).run (MultiTapeTM.frame u++encodeTuple [u])=_
  rw [Carry.run_onFirst _ _ _ _ (by simp [MultiTapeTM.length_frame,GGM.length_encodeTuple'];omega)]
  rfl
end Foundations.ThresholdDKGProofReceipt
