import Definitions.Def_HighSparkCyclicMatrix
import Definitions.Def_Open_StructuredLWEHardness

namespace FiniteAverages

theorem average_surjective_hom {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [Fintype A] [Fintype G] (L : A →+ G) (onto : Function.Surjective L) (f : G → ℚ) :
    (∑ a : A, f (L a)) / Fintype.card A = (∑ g : G, f g) / Fintype.card G := by
  classical
  have shift (g : G) : (∑ a : A, f (g + L a)) = ∑ a : A, f (L a) := by
    obtain ⟨u, rfl⟩ := onto g
    simpa [Function.comp_def] using
      Equiv.sum_comp (Equiv.addLeft u) (fun a : A => f (L a))
  have inner (a : A) : (∑ g : G, f (g + L a)) = ∑ g : G, f g := by
    simpa using Equiv.sum_comp (Equiv.addRight (L a)) f
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := A))
    (by exact_mod_cast Fintype.card_ne_zero (α := G))).mpr
  calc
    _ = ∑ g : G, ∑ a : A, f (g + L a) := by simp [shift, mul_comm]
    _ = ∑ a : A, ∑ g : G, f (g + L a) := Finset.sum_comm
    _ = _ := by simp [inner, mul_comm]

theorem average_column_sum {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup G] [Fintype G] (i₀ : I) (j₀ : J) (f : G → ℚ) :
    (∑ t : I → J → G, f (∑ i, t i j₀)) / Fintype.card (I → J → G) =
      (∑ g : G, f g) / Fintype.card G := by
  classical
  let L : (I → J → G) →+ G := {
    toFun := fun t => ∑ i, t i j₀
    map_zero' := by simp
    map_add' := by intro x y; simp [Finset.sum_add_distrib] }
  apply average_surjective_hom L _ f
  intro g
  exact ⟨fun i _ => if i = i₀ then g else 0, by simp [L]⟩

theorem centered_residue {q B : ℕ} [NeZero q] (hB : B < q)
    (z : ℤ) (lo : -(B : ℤ) ≤ z) (hi : z ≤ B) :
    (z : ZMod q).val ≤ B ∨ q ≤ (z : ZMod q).val + B := by
  have hz := ZMod.val_intCast (n := q) z
  by_cases h : 0 ≤ z
  · left
    rw [Int.emod_eq_of_lt h (by omega)] at hz
    omega
  · right
    have hr : (z + q) % q = z + q := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod_right] at hr
    omega

theorem sum_bounds {I : Type*} [Fintype I] (v : I → ℤ) (B : ℤ)
    (lo : ∀ i, -B ≤ v i) (hi : ∀ i, v i ≤ B) :
    -(Fintype.card I : ℤ) * B ≤ ∑ i, v i ∧ ∑ i, v i ≤ (Fintype.card I : ℤ) * B := by
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end FiniteAverages

namespace FiniteAverages

theorem card_centered_interval {q B : ℕ} [NeZero q] (h : 2 * B < q) :
    (Finset.univ.filter (fun x : ZMod q => x.val ≤ B ∨ q ≤ x.val + B)).card = 2 * B + 1 := by
  let s := Finset.Icc 0 B ∪ Finset.Icc (q - B) (q - 1)
  have bij : (Finset.univ.filter (fun x : ZMod q => x.val ≤ B ∨ q ≤ x.val + B)).card =
      s.card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      have ht := ZMod.val_lt x
      have hc := (Finset.mem_filter.mp hx).2
      simp only [s, Finset.mem_union, Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      exact ZMod.val_injective q hab
    · intro b hb
      simp only [s, Finset.mem_union, Finset.mem_Icc] at hb
      have hq : b < q := by omega
      have bv := ZMod.val_natCast_of_lt hq
      refine ⟨(b : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, bv⟩
      rw [bv]
      omega
  have disj : Disjoint (Finset.Icc 0 B) (Finset.Icc (q - B) (q - 1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega
  rw [bij, Finset.card_union_of_disjoint disj, Nat.card_Icc, Nat.card_Icc]
  omega

end FiniteAverages

open OpenProblems.StructuredLWEHardness

namespace LweSumCircuit

private def gates (k : Fin 4096) : DistGate 128 4 k.val :=
  if h : k.val = 0 then .const0
  else if k.val % 2 = 1 then
    if hi : k.val / 2 < 128 then .input ⟨k.val / 2, hi⟩ 0 else .const0
  else .add ⟨k.val - 2, by omega⟩ ⟨k.val - 1, by omega⟩

def circuit : DistCircuit 128 4 4096 := ⟨gates, ⟨256, by decide⟩⟩

private theorem stable {q : ℕ} (Y : Matrix (Fin 128) (Fin 4) (ZMod q))
    (i t : ℕ) (hi : i < t) (ht : t ≤ 4096) :
    evalPrefix Y gates t ht ⟨i, hi⟩ =
    evalPrefix Y gates (i+1) (by omega) ⟨i, by omega⟩ := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : i < t
    · simpa only [evalPrefix, dite_eq_left h] using ih h (by omega)
    · obtain rfl : i = t := by omega
      rfl

private def wire {q : ℕ} (Y : Matrix (Fin 128) (Fin 4) (ZMod q)) (i : Fin 4096) : ZMod q :=
  evalPrefix Y gates (i.val+1) i.isLt ⟨i.val, by omega⟩

private theorem wire_eq {q : ℕ} (Y : Matrix (Fin 128) (Fin 4) (ZMod q)) (i : Fin 4096) :
    wire Y i = evalGate Y (fun j => wire Y ⟨j.val, lt_trans j.isLt i.isLt⟩) (gates i) := by
  unfold wire
  simp only [evalPrefix, lt_self_iff_false, dite_false]
  congr 1
  funext j
  simpa only [evalPrefix, lt_self_iff_false, dite_false] using stable Y j.val i.val j.isLt i.isLt.le

private theorem inputWire {q : ℕ} (Y : Matrix (Fin 128) (Fin 4) (ZMod q))
    (i : ℕ) (hi : i < 128) :
    wire Y ⟨2*i+1, by omega⟩ = Y ⟨i, hi⟩ 0 := by
  rw [wire_eq]
  simp [gates, show (2*i+1)%2=1 by omega,
    show (2*i+1)/2=i by omega, hi, evalGate]

private theorem sumWire {q : ℕ} (Y : Matrix (Fin 128) (Fin 4) (ZMod q))
    (i : ℕ) (hi : i ≤ 128) :
    wire Y ⟨2*i, by omega⟩ = ∑ j : Fin i, Y ⟨j.val, by omega⟩ 0 := by
  induction i with
  | zero => rw [wire_eq]; simp [gates, evalGate]
  | succ i ih =>
    rw [wire_eq, Fin.sum_univ_castSucc]
    simp only [gates, show 2*(i+1) ≠ 0 by omega, dite_false, show (2*(i+1))%2 ≠ 1 by omega,
      ite_false, evalGate, show 2*(i+1)-2=2*i by omega, show 2*(i+1)-1=2*i+1 by omega]
    exact congrArg₂ (· + ·) (ih (by omega)) (inputWire Y i (by omega))

theorem eval_circuit {q : ℕ} [NeZero q] (B : ℕ) (Y : Matrix (Fin 128) (Fin 4) (ZMod q)) :
    evalDistCircuit B circuit Y = isSmallMod q B (∑ i : Fin 128, Y i 0) := by
  unfold evalDistCircuit circuit
  rw [stable Y 256 4096 (by decide) (by decide)]
  exact congrArg (isSmallMod q B) (sumWire Y 128 (by decide))
end LweSumCircuit

open OpenProblems.HighSparkCyclicMatrix LweSumCircuit
open OpenProblems.StructuredLWEHardness

private theorem accepts_real (Z : Matrix (Fin 64) (Fin 4) (ZMod 769))
    (E : Fin 128 → Fin 4 → smallErrorDomain 1) :
    evalDistCircuit 128 circuit (realSample cyclicMatrix Z E) = true := by
  rw [eval_circuit]
  let v (i : Fin 128) : ℤ := (E i 0).val - 1
  have hs : ∑ i, realSample cyclicMatrix Z E i 0 = ((∑ i, v i : ℤ) : ZMod 769) := by
    simp only [realSample, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, column_sum, zero_mul, Finset.sum_const_zero, zero_add]
    simp [errorMatrix, errorVal, v, Int.cast_sum]
  rw [hs]
  have hv := FiniteAverages.sum_bounds v 1 (by intro i; dsimp [v]; omega)
    (by intro i; have := (E i 0).isLt; change (E i 0).val < 3 at this; dsimp [v]; omega)
  have bounds : -128 ≤ ∑ i, v i ∧ ∑ i, v i ≤ 128 := by simpa using hv
  exact decide_eq_true (FiniteAverages.centered_residue (q := 769) (B := 128)
    (by decide) _ bounds.1 bounds.2)

private theorem real_one : realAcceptProb (Be := 1) cyclicMatrix (evalDistCircuit 128 circuit) = 1 := by
  classical
  unfold realAcceptProb
  simp only [accepts_real, boolToRat, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero))

private theorem uniform_value : unifAcceptProb (q := 769) (evalDistCircuit 128 circuit) = 257/769 := by
  unfold unifAcceptProb
  simp only [eval_circuit]
  let F (g : ZMod 769) := boolToRat (isSmallMod 769 128 g)
  have h := FiniteAverages.average_column_sum (G := ZMod 769) (0 : Fin 128) (0 : Fin 4) F
  change (∑ t : Fin 128 → Fin 4 → ZMod 769, F (∑ i, t i 0)) / (Fintype.card (Fin 128 → Fin 4 → ZMod 769) : ℚ) = _
  calc
    _ = _ := h
    _ = _ := ?_
  rw [ZMod.card]
  have scalar : ∑ g : ZMod 769, F g = 257 := by
    simp only [F, boolToRat, isSmallMod, decide_eq_true_eq, Finset.sum_boole]
    rw [FiniteAverages.card_centered_interval (by decide : 2*128<769)]
    norm_num
  rw [scalar]
  norm_num

theorem solution : ¬ (∀ (q m Be τN B : ℕ) [Fact (Nat.Prime q)]
      (H : Matrix (Fin (2 * m)) (Fin m) (ZMod q))
      (C : DistCircuit (2 * m) 4 (m * m)),
      64 ≤ m → 1 ≤ Be → 4 * τN * Be < q →
      hasSparkGt H (m / 2) → isGapSVPNo H τN →
      structLWEAdv (Be := Be) H (evalDistCircuit B C) ≤ (1 / 4 : ℚ)) := by
  let : Fact (Nat.Prime 769) := ⟨by norm_num⟩
  intro h
  have hb := h 769 64 1 64 128 cyclicMatrix circuit (by decide) (by decide) (by decide) spark32 gapNo64
  unfold structLWEAdv at hb
  rw [real_one, uniform_value] at hb
  norm_num at hb
