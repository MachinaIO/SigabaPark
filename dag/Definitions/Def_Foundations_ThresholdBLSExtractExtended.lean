import Definitions.Def_Foundations_ThresholdBLSRosterExtend

/-! A cap-sized physical extractor returns the victim signature even when the accepted candidate uses a smaller runtime roster. -/
namespace Foundations.ThresholdBLSExtractExtended
open SigabaNeo Cslib Pairing ThresholdBLSLinear
variable (P : Certified.Params) {n N : ℕ} (hn : n≤N)
include hn in
theorem extract (B : ℕ) (a : Fin n → F P) (v : Fin n) (J : Finset (Fin n)) (t : ℕ) (h : F P) (sig : W)
    (ok : ThresholdBLSAccountable.accepts P (fun j => BLSAggregateROM.key P (ThresholdBLSLinear.scalar P (a j))) h t J sig)
    (included : v∈J) :
    let known := SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a)
    let bits := List.ofFn (fun i : Fin n => decide (i∈J))
    (encodeTuple [known,bits,encode P h,sig]).length≤B →
      (ThresholdBLSExtractPad.machine P N B).M.run (encodeTuple [known,bits,encode P h,sig])=PMF.pure (sign P (a v) h) := by
  intro known bits fit
  have len : known.length=n*ThresholdBLSExtractTape.w P := by
    simp [known,SubsetSumVerifyTape.weights,List.length_flatten,Function.comp_def,Nat.mul_comm]
  rw [ThresholdBLSExtractPad.run _ _ _ _ _ _ _ fit (len ▸ Nat.mul_le_mul_right _ hn) (by simpa [bits] using hn)]
  dsimp only [known,bits]
  rw [ThresholdBLSRosterExtend.packed P hn,ThresholdBLSRosterExtend.leaked P hn,ThresholdBLSPadMask.exact_mask hn]
  have yes := (ThresholdBLSRosterExtend.accepts P hn a h t J sig).2 ok
  have mem : (Fin.castLEEmb hn) v∈J.map (Fin.castLEEmb hn) := Finset.mem_map.mpr ⟨v,included,rfl⟩
  classical
  simpa only [ThresholdBLSExtractTape.input,ThresholdBLSRosterExtend.agree] using ThresholdBLSExtractLaw.extract P (ThresholdBLSRosterExtend.extend P a)
    (Fin.castLE hn v) (J.map (Fin.castLEEmb hn)) t h sig yes mem

end Foundations.ThresholdBLSExtractExtended
