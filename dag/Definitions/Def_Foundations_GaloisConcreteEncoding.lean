import Definitions.Def_Foundations_GaloisConcreteField
import Definitions.Def_Foundations_GaloisBlockQueries
import Definitions.Def_Foundations_PRFOutputBlocks
import Definitions.Def_Foundations_GaloisByteTape
import Definitions.Def_Foundations_GaloisMaskForgery

/-! Section 9.7. The first transmitted bit is the constant coefficient. Bytes
and the two 64-bit byte counts are transmitted most significant bit first. -/
namespace Foundations.GaloisConcreteEncoding
open Cslib SigabaNeo GaloisPolynomial GaloisConcreteField GaloisLengths GaloisBlockQueries

theorem horner {n : ℕ} (v : Fin n → Bool) :
    GaloisBinary.eval theta (List.ofFn v) = ∑ i, GaloisBinary.digit (v i)*theta^i.val := by
  induction n with
  | zero => simp [GaloisBinary.eval]
  | succ n ih =>
    rw [List.ofFn_succ,GaloisBinary.eval,ih,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_succ]
    ring

theorem decode_word (v : BitString 128) : decode (List.ofFn v) = bits.symm v := by
  rw [decode,horner]
  have hv : bits.symm v = ∑ i, BitString.bitEquiv.symm (v i) • basis i := by
    simp [bits,Module.Basis.equivFun_symm_apply]
  rw [hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis_pow]
  cases h : v i <;> simp [GaloisBinary.digit,BitString.bitEquiv_symm_true,BitString.bitEquiv_symm_false]

def blockBits : Block ≃ BitString 128 :=
  (Equiv.arrowCongr (Equiv.refl (Fin 16)) (bigEndian 8)).trans (PRFOutputBlocks.flattenEquiv 16 8)
def lengthBits : Length × Length ≃ BitString 128 :=
  ((bigEndian 64).prodCongr (bigEndian 64)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin 64) (Fin 64) Bool).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)))

noncomputable def block : Block ≃ R := blockBits.trans bits.symm.toEquiv
noncomputable def lengthBlock : Length × Length ≃ R := lengthBits.trans bits.symm.toEquiv

theorem block_word (x : Block) : PRF.funWord (blockBits x) =
    (List.ofFn fun i => List.ofFn (bigEndian 8 (x i))).flatten := PRFOutputBlocks.flatten_eq 16 8 (fun i => bigEndian 8 (x i))

theorem length_word (a c : Length) :
    PRF.funWord (lengthBits (a,c)) = GaloisByteTape.suffix a.val c.val := by
  change List.ofFn (n:=64+64) _ = _
  rw [@List.ofFn_add Bool 64 64 (lengthBits (a,c))]
  simp only [GaloisByteTape.suffix,GaloisByteTape.len64]
  congr 1 <;> apply congrArg List.ofFn <;> funext i
  · change (Sum.elim (bigEndian 64 a) (bigEndian 64 c)) (finSumFinEquiv.symm (Fin.castAdd 64 i)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact bigEndian_bit 64 a i
  · change (Sum.elim (bigEndian 64 a) (bigEndian 64 c)) (finSumFinEquiv.symm (Fin.natAdd 64 i)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact bigEndian_bit 64 c i

theorem field_forgery (B Q : ℕ) (ask : GaloisMaskGame.Log R → PMF Input)
    (submit : GaloisMaskGame.Log R → PMF (GaloisMaskForgery.Attempt R)) :
    prob (GaloisMaskForgery.game (digest block.toEmbedding lengthBlock.toEmbedding) B Q ask submit) (·=true)
      ≤ ((B+1 : ℕ) : ℝ)/2^128 :=
  GaloisMaskForgery.bound _ _ card B Q ask submit

end Foundations.GaloisConcreteEncoding
