import Definitions.Def_Foundations_GaloisPrefixBound
import Definitions.Def_Foundations_ChainReplay

/-! Section 9.7. Compute the full authentication tag and transmit its
first t bits. Both phases execute on the compiled word machine. -/
namespace Foundations.GaloisShortTape
open Cslib SigabaNeo Tape Tape.Prog GaloisBlockQueries GaloisLengths GaloisConcreteEncoding
open GaloisSerializedDigest GaloisConcreteField GaloisPrefixBound GlueP ElGamalM
noncomputable def machine (a c t : ℕ) := (GaloisAuthTape.machine a c).andThenLin (ChainReplay.takeM t)

theorem correct (t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine x.ad.length x.ct.length t).run
      (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) =
      PMF.pure (PRF.funWord (tagPrefix t u hw tag)) := by
  intro tag
  rw [machine,Machine.run_andThenLin,GaloisAuthTape.correct,PMF.pure_bind,ChainReplay.take_law]
  apply congrArg PMF.pure
  apply List.ext_getElem
  · simp [PRF.funWord_length]; omega
  · intro i hi hj
    simp only [List.getElem_take,PRF.funWord,List.getElem_ofFn,first_bit]
    rfl

theorem resource : ∃ K : ℕ, K = 500000*GGMHM.KM*(GGMHM.KM+6*3^42*65*241) ∧
    ∀ a c t, (machine a c t).cost ≤ K*(50000*(GaloisByteTape.total a c+1))^2*(4*(t+1))^2 := by
  refine ⟨_,rfl,fun a c t => ?_⟩
  have h := cost_boundedM_le (mvL (41:Fin 42) 0 t) (lf_mvL ..) t
  have ht : (ChainReplay.takeM t).cost ≤ (GGMHM.KM+6*3^42*65*241)*(4*(t+1))^2 := by
    apply h.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [pcount_mvL];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (GaloisAuthTape.cost a c)) ht).trans_eq
  ac_rfl
end Foundations.GaloisShortTape
