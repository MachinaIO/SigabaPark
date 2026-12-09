import Definitions.Def_Foundations_SAEPGeneratedRecovery
import CslibFrontier.Probability.PMF.Expect

/-! # Transfer of blinded SAEP+ recovery to the RSA instance distribution
The input and answer use the fixed little-endian widths of rsaInstances.
The predictor only receives the public modulus and blinded ciphertext.
Both the choice of primes and the uniform challenge reside inside the
probability calculation. -/
namespace Foundations.SAEPInstanceTransfer
open SigabaNeo Cslib ROM RSA SAEPBlindAverage
open scoped ENNReal

abbrev Predictor := (N : ℕ) → ZMod N → PMF ℕ
def output (W : ℕ) {N : ℕ} : Option (ZMod N) → Word
  | some v => natWord W v.val
  | none => []

noncomputable def run (rp : RSA.Params) (b : ℕ) (P : Predictor) (N y : ℕ) : PMF Word :=
  if h : N=0 then PMF.pure [] else
    letI : NeZero N := ⟨h⟩
    (experiment (SAEPBlindUnits.units N) (P N) (y : ZMod N) rp.e (N.size-1-b)).map
      (output (2*rp.primeBits))

noncomputable def prediction (rp : RSA.Params) (b : ℕ) (P : Predictor) (N : ℕ) : ℝ≥0∞ :=
  if h : N=0 then 0 else
    letI : NeZero N := ⟨h⟩
    score (SAEPBlindUnits.units N) (P N) 1 rp.e (N.size-1-b)

noncomputable def mass (B : Machine) (D : PMF (Word × Set Word)) :=
  ∑' z,D z*(B.run z.1).toOuterMeasure z.2

theorem mass_eq (B : Machine) (D : PMF (Word × Set Word)) :
    (mass B D).toReal = B.solveProb D := rfl

private theorem conditional (rp : RSA.Params) (p q b L : ℕ) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (hl : 0<L) (large : 4*L≤b) (margin : (2*L+1)*b≤L*(p*q).size) (P : Predictor)
    (B : Machine) (factor : ℝ≥0∞) (dominates : ∀ y,y<p*q → ∀ v,
      run rp b P (p*q) y v ≤ factor * B.run (rsaWord rp (p*q) y) v) :
    prediction rp b P (p*q)^2 ≤
      factor*(∑' x,RSAHashBridge.uniformUnit (p*q) x *
        (B.run (rsaWord rp (p*q) (x^rp.e%(p*q)))) (natWord (2*rp.primeBits) x)) +
      128/(2:ℝ≥0∞)^(b/L) := by
  classical
  obtain ⟨hp,hq,_,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  have hn : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  haveI : NeZero (p*q) := ⟨by omega⟩
  let U := SAEPBlindUnits.units (p*q)
  let slack := 128/(2:ℝ≥0∞)^(b/L)
  let ok := fun x : ℕ => (B.run (rsaWord rp (p*q) (x^rp.e%(p*q)))) (natWord (2*rp.primeBits) x)
  have point (u : (ZMod (p*q))ˣ) : prediction rp b P (p*q)^2 ≤ factor*ok (u : ZMod (p*q)).val+slack := by
    have eqn : (((u:ZMod (p*q)).val^rp.e%(p*q):ℕ):ZMod (p*q)) = (u : ZMod (p*q))^rp.e := by simp
    have nz : p*q≠0 := by omega
    unfold prediction
    rw [dif_neg nz]
    apply (SAEPGeneratedRecovery.recovery rp p q b L key hl large margin u (P (p*q))).trans
    apply add_le_add_left
    unfold ok
    apply le_trans _ (dominates _ (Nat.mod_lt _ (by omega)) _)
    rw [run,dif_neg nz,eqn,PMF.map_apply]
    apply le_trans _ (ENNReal.le_tsum (some (u : ZMod (p*q))))
    simp [output]
  rw [RSAHashBridge.unitLaw _ hn,Probability.PMF.tsum_map_mul]
  change _ ≤ factor*(∑' u,U u*ok (RSAHashBridge.encodeUnit _ u))+slack
  calc _ = ∑' u,U u * prediction rp b P (p*q)^2 := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
       _ ≤ ∑' u,U u * (factor*ok (RSAHashBridge.encodeUnit _ u)+slack) :=
          tsum_le_tsum (fun u => mul_le_mul_right (point u) _)
       _ = _ := by
          simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
          rw [←ENNReal.tsum_mul_left]
          congr 1;apply tsum_congr;intro u;ring

theorem dominated_transfer (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P : Predictor) (B : Machine) (factor : ℝ≥0∞)
    (dominates : ∀ pq∈primePairs rp.primeBits rp.e,∀ y,y<pq.1*pq.2 →
      ∀ v,run rp b P (pq.1*pq.2) y v≤factor*B.run (rsaWord rp (pq.1*pq.2) y) v) :
    (∑' pq,modLaw rp keys pq * prediction rp b P (pq.1*pq.2)^2) ≤
      factor*(4*mass B (rsaInstances rp))+128/(2:ℝ≥0∞)^(b/L) := by
  classical
  let U := modLaw rp keys
  let V := fun pq : ℕ × ℕ => ∑' x,RSAHashBridge.uniformUnit (pq.1*pq.2) x *
        (B.run (rsaWord rp (pq.1*pq.2) (x^rp.e%(pq.1*pq.2)))) (natWord (2*rp.primeBits) x)
  let slack := 128/(2:ℝ≥0∞)^(b/L)
  have unitMass : mass B (RSAHashBridge.instances rp keys)=∑' pq,U pq*V pq := by
    rw [mass,RSAHashBridge.instances,Probability.PMF.tsum_bind_mul]
    apply tsum_congr;intro pq
    rw [Probability.PMF.tsum_map_mul]
    simp only [U,V,PMF.toOuterMeasure_apply_singleton]
  have full : mass B (RSAHashBridge.instances rp keys)≤4*mass B (rsaInstances rp) := by
    unfold mass
    rw [←ENNReal.tsum_mul_left]
    apply tsum_le_tsum;intro z
    exact (mul_le_mul_left (RSAHashBridge.instance_le rp keys z) _).trans_eq (mul_assoc ..)
  calc _ ≤ ∑' pq,U pq*(factor*V pq+slack) := by
          apply tsum_le_tsum;intro pq
          by_cases h : pq∈U.support
          · have inK : pq∈primePairs rp.primeBits rp.e := by
              simpa [U,modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using h
            exact mul_le_mul_right (conditional rp pq.1 pq.2 b L inK hl large (margin pq inK) P B factor
              (dominates pq inK)) _
          · change U pq*_≤U pq*_
            rw [(PMF.apply_eq_zero_iff ..).mpr h];simp
       _ = factor*mass B (RSAHashBridge.instances rp keys)+slack := by
          rw [unitMass];simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
          rw [←ENNReal.tsum_mul_left]
          congr 1;apply tsum_congr;intro pq;ring
       _ ≤ _ := add_le_add (mul_le_mul_right full _) le_rfl
theorem transfer (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P : Predictor) (B : Machine)
    (realizes : ∀ pq∈primePairs rp.primeBits rp.e,∀ y,y<pq.1*pq.2 →
      B.run (rsaWord rp (pq.1*pq.2) y)=run rp b P (pq.1*pq.2) y) :
    (∑' pq,modLaw rp keys pq * prediction rp b P (pq.1*pq.2)^2) ≤
      4*mass B (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  simpa using dominated_transfer rp keys b L hl large margin P B 1 (by
    intro pq hk y hy v
    rw [realizes pq hk y hy,one_mul])
end Foundations.SAEPInstanceTransfer
