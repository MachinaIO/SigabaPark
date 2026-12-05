import Definitions.Def_Foundations_GaloisIVDomains

/-! Section 9.7. Increment only the low big-endian counter field. An
overlap anywhere in two variable-IV counter ranges implies equality of
their high fields, for arbitrary adversarially chosen range lengths. -/
namespace Foundations.GaloisVariableCounter
open Cslib SigabaNeo Probability.PMF GaloisBlockQueries GaloisCounter GaloisPolynomial
open GaloisPrefixBound GaloisConcreteField GaloisHashedIV GaloisIVDomains

def low (j : ℕ) : Counter := ⟨j%2^32,Nat.mod_lt _ (by decide)⟩
def offset (x : Bits) (j : ℕ) : Bits :=
  let e := coordinates 96 32 rfl
  e.symm ((e x).1,bigEndian 32 ((bigEndian 32).symm (e x).2+low j))
theorem start (x : Bits) : offset x 0=x := by simp [offset,show low 0=0 by rfl]
theorem high (x : Bits) (j : ℕ) : (coordinates 96 32 rfl (offset x j)).1 = (coordinates 96 32 rfl x).1 := by
  simp [offset]
theorem unique (x : Bits) (i j : ℕ) (hi : i<2^32) (hj : j<2^32) (e : offset x i=offset x j) : i=j := by
  have H := congrArg (fun z => (bigEndian 32).symm (coordinates 96 32 rfl z).2) e
  simp only [offset,Equiv.apply_symm_apply,Equiv.symm_apply_apply,add_right_inj] at H
  simpa only [low,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val H

def ranges (x y : Bits) (m n : ℕ) : Prop := ∃ i≤m, ∃ j≤n, offset x i=offset y j

theorem implies_high (x y : Bits) (m n : ℕ) (h : ranges x y m n) :
    (coordinates 96 32 rfl x).1=(coordinates 96 32 rfl y).1 := by
  obtain ⟨i,_,j,_,e⟩ := h
  simpa only [high] using congrArg (fun z => (coordinates 96 32 rfl z).1) e

theorem adaptive_overlap {S : Type} (law : PMF S) (n B : ℕ) (left right : S → Fin n → NonceBytes)
    (m₁ m₂ : S → Fin n → ℕ)
    (valid : ∀ s i, (left s i).val.length≠12 ∧ (left s i).val≠[] ∧ left s i≠right s i ∧
      max (ivBlocks (left s i)) (ivBlocks (right s i))≤B) :
    (law.bind fun s => (uniformOfFintype R).map fun k => (s,k)).toOuterMeasure
      {z | ∃ i, ranges (initial z.2 (left z.1 i)) (initial z.2 (right z.1 i)) (m₁ z.1 i) (m₂ z.1 i)} ≤
      ENNReal.ofReal ((n:ℝ)*(((B+1:ℕ):ℝ)/2^96)) := by
  classical
  let D := law.bind fun s => (uniformOfFintype R).map fun k => (s,k)
  let test := fun z : S × R => decide (∃ i, tagPrefix 96 32 rfl (fieldIV z.2 (left z.1 i)) =
    tagPrefix 96 32 rfl (fieldIV z.2 (right z.1 i)))
  have inc : {z : S × R | ∃ i, ranges (initial z.2 (left z.1 i)) (initial z.2 (right z.1 i)) (m₁ z.1 i) (m₂ z.1 i)} ⊆
      test ⁻¹' {b | b=true} := by
    rintro ⟨s,k⟩ ⟨i,h⟩
    apply decide_eq_true
    exact ⟨i,by simpa only [tagPrefix,fieldIV,AddEquiv.apply_symm_apply] using implies_high _ _ _ _ h⟩
  apply (D.toOuterMeasure.mono inc).trans
  change D.toOuterMeasure (test ⁻¹' {b | b=true}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply]
  apply (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)).mpr
  have eq : D.map test = (law.bind fun s => (uniformOfFintype R).map fun k => test (s,k)) := by
    simp only [D,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [eq]
  exact adaptive law n B left right valid

end Foundations.GaloisVariableCounter
