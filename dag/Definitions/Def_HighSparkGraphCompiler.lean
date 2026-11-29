import Definitions.Def_Open_HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGraphCompiler

open OpenProblems.HighSparkGapSVP_V2

/-- The integer graph checks test whether the last block equals the matrix times the first. -/
def checks {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d+d)) (Fin d) ℤ :=
  Fin.append (fun i j => -T j i) (fun i j => if i = j then 1 else 0)

/-- Reduce the integer graph checks modulo the modulus in the target problem. -/
def graphMatrix {d : ℕ} (q : ℕ) (T : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d+d)) (Fin d) (ZMod q) := fun i j => (checks T i j : ZMod q)

private theorem l1_pair {d : ℕ} (x y : Fin d → ℤ) :
    l1Norm (Fin.append x y) = l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem residual {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (x y : Fin d → ℤ)
    (j : Fin d) : ∑ i, Fin.append x y i * checks T i j = y j - T.mulVec x j := by
  rw [Fin.sum_univ_add]
  simp only [checks, Fin.append_left, Fin.append_right]
  simp [Matrix.mulVec, dotProduct, mul_ite, mul_comm, sub_eq_neg_add]

private theorem exact_dual {q d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (w : Fin (d+d) → ℤ) : inDualLattice (graphMatrix q T) w ↔
    ∀ j, (q : ℤ) ∣ ∑ i, w i * checks T i j := by
  unfold inDualLattice graphMatrix
  simp only [← Int.cast_mul, ← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem lift_zero {q : ℕ} {v : ℤ} (hd : (q : ℤ) ∣ v) (hv : v.natAbs < q) : v = 0 := by
  by_contra hn
  obtain ⟨z, hz⟩ := hd
  have hdn : q ∣ v.natAbs := ⟨z.natAbs, by rw [hz, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact (Nat.not_le_of_lt hv) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdn)

/-- Under a height bound, every short modular relation lifts to the exact integer graph. -/
theorem lift_graph {q d M τ : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, (checks T i j).natAbs ≤ M) (hq : M * τ < q)
    (x y : Fin d → ℤ) (hw : l1Norm (Fin.append x y) ≤ τ)
    (hd : inDualLattice (graphMatrix q T) (Fin.append x y)) : y = T.mulVec x := by
  funext j
  apply sub_eq_zero.mp
  rw [← residual]
  apply lift_zero ((exact_dual T _).mp hd j)
  have hbound : (∑ i, Fin.append x y i * checks T i j).natAbs ≤ M * l1Norm (Fin.append x y) := by
    apply le_trans (Int.natAbs_sum_le _ _)
    unfold l1Norm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hM i j)
  exact lt_of_le_of_lt (le_trans hbound (Nat.mul_le_mul_left M hw)) hq

/-- A short nonzero integer graph vector gives the YES promise for every modulus. -/
theorem graph_yes {d q τ : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ)
    (hx : isNonzeroVec x) (h : l1Norm x + l1Norm (T.mulVec x) ≤ τ) :
    isGapSVPYes (graphMatrix q T) τ := by
  refine ⟨Fin.append x (T.mulVec x), ?_, (exact_dual T _).mpr ?_, by simpa [l1_pair] using h⟩
  · obtain ⟨i, hi⟩ := hx
    exact ⟨Fin.castAdd d i, by simpa using hi⟩
  · intro j
    simp [residual]

/-- Soundness of the graph under an explicit modular no-wrap bound. -/
theorem graph_no {q d M τ : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, (checks T i j).natAbs ≤ M) (hq : M * τ < q)
    (h : ∀ x, isNonzeroVec x → τ < l1Norm x + l1Norm (T.mulVec x)) :
    isGapSVPNo (graphMatrix q T) τ := by
  intro w hw hd
  let x := fun i : Fin d => w (Fin.castAdd d i)
  let y := fun i : Fin d => w (Fin.natAdd d i)
  have he : Fin.append x y = w := Fin.append_castAdd_natAdd
  by_contra! hshort
  rw [← he] at hw hd hshort
  have hy := lift_graph T hM hq x y hshort hd
  have hx : isNonzeroVec x := by
    by_contra hzero
    have h0 : x = 0 := by
      apply funext
      intro i
      by_contra hi
      exact hzero ⟨i, hi⟩
    rw [h0, Matrix.mulVec_zero] at hy
    obtain ⟨i, hi⟩ := hw
    rw [h0, hy] at hi
    apply hi
    exact Fin.addCases (motive := fun i => Fin.append (0 : Fin d → ℤ) (0 : Fin d → ℤ) i = 0)
      (fun _ => by simp only [Fin.append_left, Pi.zero_apply])
      (fun _ => by simp only [Fin.append_right, Pi.zero_apply]) i
  rw [hy, l1_pair] at hshort
  exact (Nat.not_lt_of_ge hshort) (h x hx)

private theorem l1_add {d : ℕ} (u v : Fin d → ℤ) :
    l1Norm (u+v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Int.natAbs_add_le (u i) (v i))

private theorem l1_sub {d : ℕ} (u v : Fin d → ℤ) :
    l1Norm (u-v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Int.natAbs_sub_le (u i) (v i))

private theorem l1_scale {d : ℕ} (D : ℕ) (x : Fin d → ℤ) :
    l1Norm ((D : ℤ) • x) = D * l1Norm x := by
  simp [l1Norm, Finset.mul_sum, Pi.smul_apply, Int.natAbs_mul]

/-- Maximum column L1 norm controls the integer matrix operator in L1. -/
theorem l1_operator {d a : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ j, (∑ i, (A i j).natAbs) ≤ a) (v : Fin d → ℤ) :
    l1Norm (A.mulVec v) ≤ a * l1Norm v := by
  unfold l1Norm
  calc
    _ ≤ ∑ i, ∑ j, (A i j).natAbs * (v j).natAbs := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Matrix.mulVec, dotProduct, Int.natAbs_mul] using
        Int.natAbs_sum_le Finset.univ (fun j => A i j * v j)
    _ = ∑ j, (∑ i, (A i j).natAbs) * (v j).natAbs := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ a * ∑ j, (v j).natAbs := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (hA j))

/-- Scale the source lattice basis and mix its rows by a bounded integer perturbation. -/
def perturbed {d : ℕ} (D : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ) :=
  ((D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) + A) * B

theorem perturbation_bounds {d a : ℕ} (D : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ j, (∑ i, (A i j).natAbs) ≤ a) (z : Fin d → ℤ) :
    (D-a) * l1Norm (B.mulVec z) ≤ l1Norm ((perturbed D A B).mulVec z) ∧
    l1Norm ((perturbed D A B).mulVec z) ≤ (D+a) * l1Norm (B.mulVec z) := by
  let v := B.mulVec z
  have he : (perturbed D A B).mulVec z = (D : ℤ) • v + A.mulVec v := by
    simp [perturbed, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, v]
  rw [he]
  have hup := l1_add ((D : ℤ) • v) (A.mulVec v)
  have hlo := l1_sub ((D : ℤ) • v + A.mulVec v) (A.mulVec v)
  rw [add_sub_cancel_right, l1_scale] at hlo
  rw [l1_scale] at hup
  have ha := l1_operator A hA v
  change (D-a)*l1Norm v ≤ _ ∧ _ ≤ (D+a)*l1Norm v
  rw [Nat.sub_mul, Nat.add_mul]
  omega

/-- YES transfer with an explicit cost for the coefficient vector. -/
theorem perturbed_yes {d q a D R Y τY : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ j, (∑ i, (A i j).natAbs) ≤ a) (z : Fin d → ℤ) (hz : isNonzeroVec z)
    (hR : l1Norm z ≤ R) (hY : l1Norm (B.mulVec z) ≤ Y)
    (hτ : R+(D+a)*Y ≤ τY) :
    isGapSVPYes (graphMatrix q (perturbed D A B)) τY := by
  apply graph_yes _ z hz
  exact le_trans (Nat.add_le_add hR (le_trans (perturbation_bounds D A B hA z).2
    (Nat.mul_le_mul_left _ hY))) hτ

/-- NO transfer with an explicit coefficient-height and slack requirement. -/
theorem perturbed_no {d q a D M L τN : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ j, (∑ i, (A i j).natAbs) ≤ a)
    (hM : ∀ i j, (checks (perturbed D A B) i j).natAbs ≤ M)
    (hq : M * τN < q) (hN : ∀ z, isNonzeroVec z → L ≤ l1Norm (B.mulVec z))
    (hτ : τN < (D-a)*L) :
    isGapSVPNo (graphMatrix q (perturbed D A B)) τN := by
  apply graph_no _ hM hq
  intro z hz
  have hb := (perturbation_bounds D A B hA z).1
  have := Nat.mul_le_mul_left (D-a) (hN z hz)
  omega

/-- For an integer source gap strictly greater than two, this scale absorbs all
coefficient-vector and perturbation costs. -/
theorem choose_scale (a R Y L : ℕ) (h : 2*Y < L) :
    let D := a + 4*a*Y + 2*R + 1
    2*(R+(D+a)*Y) < (D-a)*L := by
  dsimp
  have hL : 2*Y+1 ≤ L := by omega
  have he : a + 4*a*Y + 2*R + 1 - a = 4*a*Y+2*R+1 := by omega
  rw [he]
  calc
    _ < (4*a*Y+2*R+1)*(2*Y+1) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hL

private theorem weight_pair {q d : ℕ} (x y : Fin d → ZMod q) :
    hammingWeightModQ (Fin.append x y) = hammingWeightModQ x + hammingWeightModQ y := by
  simp only [hammingWeightModQ, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Reduction of the graph transform acting on an arbitrary modular coefficient vector. -/
def modTransform {d : ℕ} (q : ℕ) (T : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) (ZMod q) := fun i j => (T i j : ZMod q)

private theorem modular_residual {q d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (x y : Fin d → ZMod q) (j : Fin d) :
    ∑ i, Fin.append x y i * graphMatrix q T i j = y j - (modTransform q T).mulVec x j := by
  rw [Fin.sum_univ_add]
  simp only [graphMatrix, checks, Fin.append_left, Fin.append_right, Int.cast_neg]
  simp [modTransform, Matrix.mulVec, dotProduct, apply_ite, mul_comm, sub_eq_neg_add]

/-- The two-block graph has large spark exactly when every nonzero coefficient
vector and its modular image have large combined support. -/
theorem graph_spark_iff {q d k : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) :
    hasSparkGt (graphMatrix q T) k ↔ ∀ x : Fin d → ZMod q, (∃ i, x i ≠ 0) →
      k < hammingWeightModQ x + hammingWeightModQ ((modTransform q T).mulVec x) := by
  constructor
  · intro hs x hx
    let y := (modTransform q T).mulVec x
    have hn : ∃ i, Fin.append x y i ≠ 0 := by
      obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.castAdd d i, by simpa using hi⟩
    have hz : ∀ j, ∑ i, Fin.append x y i * graphMatrix q T i j = 0 := by
      simp only [modular_residual, y, sub_self, implies_true]
    exact (weight_pair x y) ▸ hs _ hn hz
  · intro hs v hv hz
    let x := fun i : Fin d => v (Fin.castAdd d i)
    let y := fun i : Fin d => v (Fin.natAdd d i)
    have he : Fin.append x y = v := Fin.append_castAdd_natAdd
    rw [← he] at hv hz ⊢
    have hy : y = (modTransform q T).mulVec x := by
      funext j
      exact sub_eq_zero.mp ((modular_residual T x y j) ▸ hz j)
    have hx : ∃ i, x i ≠ 0 := by
      by_contra! hzero
      have hx0 : x = 0 := funext hzero
      rw [hx0, Matrix.mulVec_zero] at hy
      obtain ⟨i, hi⟩ := hv
      rw [hx0, hy] at hi
      apply hi
      exact Fin.addCases (motive := fun i => Fin.append (0 : Fin d → ZMod q) (0 : Fin d → ZMod q) i = 0)
        (fun _ => by simp only [Fin.append_left, Pi.zero_apply])
        (fun _ => by simp only [Fin.append_right, Pi.zero_apply]) i
    rw [weight_pair, hy]
    exact hs x hx

/-- The usual minor criterion in support form. It suffices that no nonzero vector
on I has its image supported on J when their combined sizes are at most k. -/
theorem graph_spark_of_restrictions {q d k : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ (I J : Finset (Fin d)), I.card + J.card ≤ k →
      ∀ x : Fin d → ZMod q, (∀ i ∉ I, x i = 0) →
      (∀ j ∉ J, ((modTransform q T).mulVec x) j = 0) → x = 0) :
    hasSparkGt (graphMatrix q T) k := by
  apply (graph_spark_iff _).mpr
  intro x hx
  by_contra! hsmall
  have hzero := h (Finset.univ.filter (fun i => x i ≠ 0))
    (Finset.univ.filter (fun j => ((modTransform q T).mulVec x) j ≠ 0)) hsmall x
    (by simp) (by simp)
  obtain ⟨i, hi⟩ := hx
  exact hi (congrFun hzero i)

/-- The parity-check syndrome of an integer lift. -/
def syndrome {q N m : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q)) (x : Fin N → ℤ) :
    Fin m → ZMod q := fun j => ∑ i, (x i : ZMod q) * H i j

/-- The NO distance makes the syndrome map injective on the ball of radius τY
when two such radii fit under the NO threshold. -/
theorem unique_short_lift {q N m τY τN : ℕ} (H : Matrix (Fin N) (Fin m) (ZMod q))
    (hNo : isGapSVPNo H τN) (hgap : 2*τY ≤ τN)
    (x y : Fin N → ℤ) (hx : l1Norm x ≤ τY) (hy : l1Norm y ≤ τY)
    (he : syndrome H x = syndrome H y) : x = y := by
  by_contra hne
  have hn : isNonzeroVec (x-y) := by
    by_contra h
    apply hne
    funext i
    apply sub_eq_zero.mp
    by_contra hi
    exact h ⟨i, hi⟩
  have hd : inDualLattice H (x-y) := by
    intro j
    simpa [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, syndrome] using
      sub_eq_zero.mpr (congrFun he j)
  have hl := l1_sub x y
  have hh := hNo (x-y) hn hd
  omega

/-- To hit all r-bit projections with short vectors, a list of syndrome shifts
for a fixed NO matrix must contain at least one index per pattern. -/
theorem projected_shift_lower_bound {q N m τY τN r : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin N) (Fin m) (ZMod q)) (hNo : isGapSVPNo H τN) (hgap : 2*τY ≤ τN)
    (P : (Fin N → ℤ) → Fin r → Bool) (shifts : ι → Fin m → ZMod q)
    (cover : ∀ b : Fin r → Bool, ∃ (i : ι) (x : Fin N → ℤ),
      P x = b ∧ l1Norm x ≤ τY ∧ syndrome H x = shifts i) : 2^r ≤ Fintype.card ι := by
  classical
  choose f x hP hL hS using cover
  have hinj : Function.Injective f := by
    intro b c h
    have he : syndrome H (x b) = syndrome H (x c) :=
      (hS b).trans ((congrArg shifts h).trans (hS c).symm)
    have hxc := unique_short_lift H hNo hgap _ _ (hL b) (hL c) he
    exact (hP b).symm.trans ((congrArg P hxc).trans (hP c))
  simpa using Fintype.card_le_of_injective f hinj

end OpenProblems.HighSparkGraphCompiler
