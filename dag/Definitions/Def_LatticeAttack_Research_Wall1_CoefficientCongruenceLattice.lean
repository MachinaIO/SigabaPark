import Definitions.Def_LatticeAttack_Research_Wall1_AffineCoefficientPartition

set_option autoImplicit true

/-! Integer coordinates for a normalized coefficient congruence lattice. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientCongruenceLattice
open Finset
open scoped Classical

abbrev Coordinates {h r : ℕ} (a : Fin r ↪ Fin h) :=
  (Fin r → ℤ) × ({i : Fin h // i ∉ Set.range a} → ℤ)

def encode {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (p : Coordinates a) (i : Fin h) : ℤ :=
  (∑ j, L i j * p.1 j) + if hi : i ∉ Set.range a then 3329 * p.2 ⟨i,hi⟩ else 0

/-- The selected coordinates are unchanged by the integer encoding. -/
theorem encode_basis {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (hL : ∀ i j, L (a i) j = if i = j then 1 else 0)
    (p : Coordinates a) (i : Fin r) : encode a L p (a i) = p.1 i := by
  simp [encode, hL, ite_mul]

/-- The basis values and complementary multiples of q are unique. -/
theorem encode_injective {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (hL : ∀ i j, L (a i) j = if i = j then 1 else 0) :
    Function.Injective (encode a L) := by
  intro p q he
  have hu : p.1 = q.1 := by
    funext i
    simpa only [encode_basis a L hL] using congrFun he (a i)
  have hv : p.2 = q.2 := by
    funext i
    have hi := congrFun he i.val
    simp only [encode, dif_pos i.property, hu] at hi
    exact mul_left_cancel₀ (by norm_num : (3329 : ℤ) ≠ 0) (add_left_cancel hi)
  exact Prod.ext hu hv

/-- Every vector satisfying the modular reconstruction has integer coordinates. -/
theorem exists_encode {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (hL : ∀ i j, L (a i) j = if i = j then 1 else 0)
    (x : Fin h → ℤ)
    (hx : ∀ i, (x i : ZMod 3329) = ∑ j, (L i j : ZMod 3329) * (x (a j) : ZMod 3329)) :
    ∃ p : Coordinates a, encode a L p = x := by
  have hd (i : Fin h) : (3329 : ℤ) ∣ x i - ∑ j, L i j * x (a j) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3329).mp
    push_cast
    exact sub_eq_zero.mpr (hx i)
  choose w hw using hd
  refine ⟨(fun j ↦ x (a j), fun i ↦ w i.val), ?_⟩
  funext i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hi
    exact encode_basis a L hL _ j
  · simp only [encode, dif_pos hi]
    have hh := hw i
    omega

/-- The integer encoding satisfies the modular reconstruction. -/
theorem encode_satisfies {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (hL : ∀ i j, L (a i) j = if i = j then 1 else 0) (p : Coordinates a) :
    ∀ i, (encode a L p i : ZMod 3329) =
      ∑ j, (L i j : ZMod 3329) * (encode a L p (a j) : ZMod 3329) := by
  intro i
  simp only [encode_basis a L hL]
  have hq : (3329 : ZMod 3329) = 0 := by decide +kernel
  unfold encode
  split_ifs <;> push_cast <;> simp [hq]

/-- Canonical integer representatives of a coefficient matrix. -/
def lift {h r : ℕ} (c : Fin h → Fin r → ZMod 3329) : Fin h → Fin r → ℤ :=
  fun i j ↦ (c i j).val

theorem lift_basis {h r : ℕ} (a : Fin r ↪ Fin h) (c : Fin h → Fin r → ZMod 3329)
    (hc : ∀ j, c (a j) = Pi.single j 1) :
    ∀ i j, lift c (a i) j = if i = j then 1 else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [lift, hc, Pi.single_eq_same, ZMod.val_one_eq_one_mod]
    norm_num
  · norm_num [lift, hc, Pi.single_apply, hij, Ne.symm hij]

/-- The exact finite scalar alphabet is contained in the explicitly encoded integer lattice. -/
theorem scalar_exists_encode {h r : ℕ} (a : Fin r ↪ Fin h)
    (c : Fin h → Fin r → ZMod 3329) (hc : ∀ j, c (a j) = Pi.single j 1)
    (v : AffineCoefficientPartition.Scalar h) (hv : AffineCoefficientPartition.satisfies a c v) :
    ∃ p : Coordinates a, encode a (lift c) p = fun i ↦ (v i).val := by
  apply exists_encode a (lift c) (lift_basis a c hc)
  intro i
  simpa only [lift, Int.cast_natCast, ZMod.natCast_zmod_val] using hv i

/-- A finite scalar partition has an injective integer-coordinate parametrization. -/
theorem scalar_coordinate_embedding {h r : ℕ} (a : Fin r ↪ Fin h)
    (c : Fin h → Fin r → ZMod 3329) (hc : ∀ j, c (a j) = Pi.single j 1) :
    ∃ f : {v : AffineCoefficientPartition.Scalar h //
        AffineCoefficientPartition.satisfies a c v} ↪ Coordinates a,
      ∀ v, encode a (lift c) (f v) = fun i ↦ (v.val i).val := by
  have hex (v : {v : AffineCoefficientPartition.Scalar h //
      AffineCoefficientPartition.satisfies a c v}) := scalar_exists_encode a c hc v.val v.property
  choose f hf using hex
  have hi : Function.Injective f := by
    intro v w he
    have hvw : (fun i ↦ (v.val i).val) = fun i ↦ (w.val i).val := by
      rw [← hf v, ← hf w, he]
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun hvw i)
  exact ⟨⟨f,hi⟩,hf⟩

end SigabaNeo.Wall1.CoefficientCongruenceLattice
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.encode_injective
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.scalar_exists_encode
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.encode_satisfies

#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.scalar_coordinate_embedding
