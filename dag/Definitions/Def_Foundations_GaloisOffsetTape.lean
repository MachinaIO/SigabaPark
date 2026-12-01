import Definitions.Def_Foundations_GaloisReservedAddress
import Definitions.Def_Foundations_CTR_RedProgs
import Definitions.Def_Foundations_ChainReplay

/-! Apply a public inc32 offset to a runtime GCM counter block. Carries are
confined to its low 32 bits, including when the addition wraps. -/
namespace Foundations.GaloisOffsetTape
open SigabaNeo Cslib Turing Tape Tape.Prog GaloisBlockQueries GaloisCounter GaloisPrefixBound
open GaloisLaneCoupling GaloisVariableCounter GlueP ElGamalM GGMHM
theorem numeric (n : ℕ) (x : Fin (2^n)) : bitsVal (PRF.funWord (bigEndian n x))=x.val := by
  have rev : PRF.funWord (bigEndian n x)=(PRF.funWord ((BitString.equivFin n).symm x)).reverse := by
    apply List.ext_getElem
    · simp [PRF.funWord_length]
    · intro i h₁ h₂
      simp only [PRF.funWord,List.getElem_ofFn,List.getElem_reverse,List.length_ofFn]
      rw [bigEndian_bit,BitString.equivFin_symm_apply]
  rw [rev,CTRR.bitsVal_reverse_funWord,Equiv.apply_symm_apply]
theorem splitWord (x : Bits) : PRF.funWord x=PRF.funWord (hi x)++PRF.funWord (lo x) := by
  change List.ofFn (n:=96+32) x = _
  exact List.ofFn_add (n:=96) (m:=32) (f:=x)
theorem addWord (a b : Counter) :
    (carryOp addBit (PRF.funWord (bigEndian 32 a)) (PRF.funWord (bigEndian 32 b))).2 =
      PRF.funWord (bigEndian 32 (a+b)) := by
  apply CTRR.bitsVal_inj
  · simp [length_carryOp,PRF.funWord_length]
  · rw [bitsVal_add _ _ (by simp [PRF.funWord_length]),numeric,numeric,numeric,PRF.funWord_length]
    rfl
def program (j : ℕ) : Prog 42 :=
  mvL 41 0 96 ⨾ putW 1 (PRF.funWord (bigEndian 32 (low j))) ⨾ .prim (.carry addBit 0 1) ⨾ mvL 41 0 32
noncomputable def machine (j : ℕ) := boundedM (program j) 128
theorem shape (j : ℕ) : (program j).LoopFree ∧ (program j).CoinFree := by
  refine ⟨⟨lf_mvL ..,loopFree_putW ..,trivial,lf_mvL ..⟩,?_⟩
  simp only [program,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cf_mvL ..,coinFree_putW ..,trivial,cf_mvL ..⟩
theorem run (j : ℕ) (x : Bits) :
    (machine j).run (PRF.funWord x)=PMF.pure (PRF.funWord (offset x j)) := by
  rw [machine,run_boundedM _ (shape j).1 (shape j).2,List.take_of_length_le (by simp [PRF.funWord_length])]
  apply congrArg PMF.pure
  let a := (bigEndian 32).symm (lo x)
  have atLow : lo x=bigEndian 32 a := (Equiv.apply_symm_apply ..).symm
  have s := splitWord x
  have cut : (PRF.funWord x).take 96=PRF.funWord (hi x) := by rw [s];simp [← PRF.funWord_length (hi x)]
  have tail : (PRF.funWord x).drop 96=PRF.funWord (lo x) := by rw [s];simp [← PRF.funWord_length (hi x)]
  simp only [program,run_seq,run_mvL (by decide : (41:Fin 42)≠0),run_putW,run_prim,Prim.apply,
    Function.update_self,Function.update_of_ne,ne_eq,Fin.reduceEq,not_false_eq_true,inputStore,cut,tail]
  rw [splitWord (offset x j)]
  have val := addWord a (low j)
  rw [← atLow] at val
  simp [hi,lo,offset] at *
  rw [val,List.take_of_length_le (by simp [PRF.funWord_length])]
  rfl
theorem resource : ∃ K : ℕ,K=(KM+6*3^42*65*241)*1024^2 ∧ ∀ j,(machine j).cost≤K := by
  refine ⟨_,rfl,fun j => ?_⟩
  apply (cost_boundedM_le _ (shape j).1 128).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [program,pcount,pcount_mvL,PRF.funWord_length]
end Foundations.GaloisOffsetTape
