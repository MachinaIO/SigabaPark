import Definitions.Def_BoundedHighSparkMixing

namespace OpenProblems.RectangularGapCompletion

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler

/-- Embed a rectangular integral basis into a square block-triangular matrix. -/
def complete {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ) (K T : ℕ) :
    Matrix (Fin (d+r)) (Fin (d+r)) ℤ :=
  (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ) 0 ((K : ℤ) • B)
    ((T : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

/-- The determinant is independent of the rectangular matrix. -/
theorem determinant {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ) (K T : ℕ) :
    (complete B K T).det = (T : ℤ)^r := by
  simp only [complete, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, one_mul]

/-- A positive diagonal below a prime modulus produces an invertible reduction. -/
theorem invertible_mod {r d q K T : ℕ} [Fact (Nat.Prime q)] (B : Matrix (Fin r) (Fin d) ℤ)
    (hT : 0 < T) (hTq : T < q) : IsUnit (modTransform q (complete B K T)).det := by
  change IsUnit (((Int.castRingHom (ZMod q)).mapMatrix (complete B K T)).det)
  rw [← RingHom.map_det, determinant, map_pow]
  apply IsUnit.pow
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hcast : (T : ZMod q) = 0 := by simpa using hz
  have := congrArg ZMod.val hcast
  simp [ZMod.val_natCast_of_lt hTq] at this
  omega

private theorem pair_norm {d r : ℕ} (x : Fin d → ℤ) (y : Fin r → ℤ) :
    l1Norm (Fin.append x y) = l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private theorem scale_norm {r : ℕ} (K : ℕ) (x : Fin r → ℤ) :
    l1Norm ((K : ℤ) • x) = K*l1Norm x := by
  simp [l1Norm, Finset.mul_sum, Int.natAbs_mul]

/-- Multiplication acts by (x,y) ↦ (x,K Bx+Ty). -/
theorem action {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ) (K T : ℕ)
    (x : Fin d → ℤ) (y : Fin r → ℤ) :
    (complete B K T).mulVec (Fin.append x y) =
      Fin.append x ((K : ℤ) • B.mulVec x + (T : ℤ) • y) := by
  funext i
  refine Fin.addCases (motive := fun i => _ = Fin.append x ((K : ℤ) • B.mulVec x + (T : ℤ) • y) i) ?_ ?_ i
  · intro t
    change (∑ j, complete B K T (Fin.castAdd r t) j * Fin.append x y j) = _
    rw [Fin.sum_univ_add]
    simp only [complete, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Fin.append_left, Fin.append_right]
    simp [Matrix.one_apply, ite_mul]
  · intro t
    change (∑ j, complete B K T (Fin.natAdd d t) j * Fin.append x y j) = _
    rw [Fin.sum_univ_add]
    simp only [complete, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Fin.append_left, Fin.append_right, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.one_apply, Matrix.mulVec, dotProduct, ← Finset.mul_sum, mul_assoc, mul_ite, ite_mul]

/-- Maximum-entry height of the completed basis. -/
theorem height {r d b K T : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (hb : ∀ i j, (B i j).natAbs ≤ b) :
    ∀ i j, ((complete B K T) i j).natAbs ≤ max 1 (max (K*b) T) := by
  intro i j
  have h1 : 1 ≤ max 1 (max (K*b) T) := le_max_left _ _
  have hk : K*b ≤ max 1 (max (K*b) T) := (le_max_left _ _).trans (le_max_right _ _)
  have ht : T ≤ max 1 (max (K*b) T) := (le_max_right _ _).trans (le_max_right _ _)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [complete, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      Int.natAbs_mul, Int.natAbs_natCast, Matrix.one_apply, Matrix.zero_apply]
  · split <;> simp [h1]
  · simp
  · exact (Nat.mul_le_mul_left _ (hb _ _)).trans hk
  · split <;> simp [ht]

/-- A short YES witness in the rectangular basis survives with zero padding. -/
theorem yes_vector {r d K T R Y : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (x : Fin d → ℤ) (hn : isNonzeroVec x) (hR : l1Norm x ≤ R) (hY : l1Norm (B.mulVec x) ≤ Y) :
    ∃ w, isNonzeroVec w ∧ l1Norm w ≤ R ∧ l1Norm ((complete B K T).mulVec w) ≤ R+K*Y := by
  refine ⟨Fin.append x (0 : Fin r → ℤ), ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hn
    exact ⟨Fin.castAdd r i, by simpa using hi⟩
  · rw [pair_norm]; simpa [l1Norm] using hR
  · rw [action, smul_zero, add_zero, pair_norm, scale_norm]
    exact Nat.add_le_add hR (Nat.mul_le_mul_left _ hY)

private theorem row_height {r d b : ℕ} (B : Matrix (Fin r) (Fin d) ℤ) (hb : ∀ i j, (B i j).natAbs ≤ b)
    (x : Fin d → ℤ) (i : Fin r) : (B.mulVec x i).natAbs ≤ b*l1Norm x := by
  change (∑ j, B i j * x j).natAbs ≤ _
  apply (Int.natAbs_sum_le _ _).trans
  unfold l1Norm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (hb i j)

private theorem coordinate_le {r : ℕ} (y : Fin r → ℤ) (i : Fin r) :
    (y i).natAbs ≤ l1Norm y :=
  Finset.single_le_sum (f := fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every nonzero vector has output L1 norm at least KG if T excludes short wraps. -/
theorem no_vectors {r d K T b G : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (hb : ∀ i j, (B i j).natAbs ≤ b) (hT : (1+K*b)*(K*G) < T)
    (hN : ∀ x, isNonzeroVec x → G ≤ l1Norm (B.mulVec x)) :
    ∀ w, isNonzeroVec w → K*G ≤ l1Norm ((complete B K T).mulVec w) := by
  intro w hw
  let x := fun i : Fin d => w (Fin.castAdd r i)
  let y := fun i : Fin r => w (Fin.natAdd d i)
  have he : Fin.append x y = w := Fin.append_castAdd_natAdd
  let v := (K : ℤ) • B.mulVec x + (T : ℤ) • y
  by_contra! hsmall
  rw [← he, action, pair_norm] at hsmall
  change l1Norm x + l1Norm v < K*G at hsmall
  have hy : y = 0 := by
    funext i
    by_contra hn
    have heq : (T : ℤ) * y i = v i - (K : ℤ) * B.mulVec x i := by dsimp [v]; ring
    have ht : T ≤ ((T : ℤ) * y i).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)
    rw [heq] at ht
    have hb' := Nat.mul_le_mul_left K (row_height B hb x i)
    have hz := Int.natAbs_sub_le (v i) ((K : ℤ) * B.mulVec x i)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hz
    have h1 := coordinate_le v i
    have h2 : K*(b*l1Norm x) ≤ K*b*(K*G) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hT
    omega
  have hx : isNonzeroVec x := by
    obtain ⟨i,hi⟩ := hw
    rw [← he] at hi
    by_contra hn
    have hh : x = 0 := by
      funext i
      by_contra hx
      exact hn ⟨i,hx⟩
    rw [hh,hy] at hi
    apply hi
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
  have hv : v = (K : ℤ) • B.mulVec x := by simp [v,hy]
  rw [hv, scale_norm] at hsmall
  have := Nat.mul_le_mul_left K (hN x hx)
  omega

theorem strict_gap {R Y G : ℕ} (h : 2*Y < G) :
    2*(R+(2*R+1)*Y) < (2*R+1)*G := by
  calc
    _ < (2*R+1)*(2*Y+1) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A rectangular family with a strict factor-two L1 gap produces a square
source family with uniform determinant, uniform height and bounded YES
coefficients. All parameters depend only on the stated shape and bounds. -/
theorem complete_family {Φ : Type*} {r d q b R Y G : ℕ} [Fact (Nat.Prime q)]
    (B : Φ → Matrix (Fin r) (Fin d) ℤ) (sat : Φ → Prop)
    (heightB : ∀ φ i j, ((B φ) i j).natAbs ≤ b)
    (yes : ∀ φ, sat φ → ∃ x, isNonzeroVec x ∧ l1Norm x ≤ R ∧ l1Norm ((B φ).mulVec x) ≤ Y)
    (no : ∀ φ, ¬sat φ → ∀ x, isNonzeroVec x → G ≤ l1Norm ((B φ).mulVec x))
    (hgap : 2*Y < G) :
    let K := 2*R+1
    let T := (1+K*b)*(K*G)+1
    T < q →
      2*(R+K*Y) < K*G ∧
      ∀ φ, IsUnit (modTransform q (complete (B φ) K T)).det ∧
        (∀ i j, ((complete (B φ) K T) i j).natAbs ≤ T) ∧
        (sat φ → ∃ w, isNonzeroVec w ∧ l1Norm w ≤ R ∧
          l1Norm ((complete (B φ) K T).mulVec w) ≤ R+K*Y) ∧
        (¬sat φ → ∀ w, isNonzeroVec w → K*G ≤ l1Norm ((complete (B φ) K T).mulVec w)) := by
  intro K T hq
  have hKG : 0 < K*G := by exact Nat.mul_pos (by dsimp [K]; omega) (by omega)
  have hbase : (1+K*b)*(K*G) < T := Nat.lt_succ_self _
  have hb : K*b ≤ T := by
    have := Nat.le_mul_of_pos_right (1+K*b) hKG
    omega
  have hpos : 0 < T := by omega
  refine ⟨strict_gap hgap, fun φ => ⟨invertible_mod _ hpos hq, ?_, ?_, ?_⟩⟩
  · intro i j
    exact (height _ (heightB φ) i j).trans (max_le (by omega) (max_le hb le_rfl))
  · intro hφ
    obtain ⟨x,hn,hR,hY⟩ := yes φ hφ
    exact yes_vector _ x hn hR hY
  · intro hφ
    exact no_vectors _ (heightB φ) hbase (no φ hφ)

end OpenProblems.RectangularGapCompletion


namespace OpenProblems.RectangularGapCompletion

/-- A strict upper threshold for the determinant base and for no-wrap after graph mixing. -/
def modulusEnvelope (m b R Y G : ℕ) : ℕ :=
  let K := 2*R+1
  let T := 1+(1+K*b)*K*G
  let Y' := R+K*Y
  let a := 255*m
  let D := a+4*a*Y'+2*R+1
  let τ := R+(D+a)*Y'
  256+T+(1+(D+a)*(1+K*b+T))*(2*τ)

private theorem envelope_le {m b R Y G U : ℕ} (hm : m ≤ U) (hb : b ≤ U)
    (hr : R ≤ U) (hy : Y ≤ U) (hg : G ≤ U) :
    modulusEnvelope m b R Y G ≤ modulusEnvelope U U U U U := by
  unfold modulusEnvelope
  dsimp only
  gcongr

private theorem envelope_polynomial {U : ℕ} (hu : 256 ≤ U) :
    2*modulusEnvelope U U U U U ≤ U^16 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  unfold modulusEnvelope
  dsimp only
  ring_nf
  nlinarith only [Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3),Nat.zero_le (v^4),
    Nat.zero_le (v^5),Nat.zero_le (v^6),Nat.zero_le (v^7),Nat.zero_le (v^8),
    Nat.zero_le (v^9),Nat.zero_le (v^10),Nat.zero_le (v^11),Nat.zero_le (v^12),
    Nat.zero_le (v^13),Nat.zero_le (v^14),Nat.zero_le (v^15),Nat.zero_le (v^16)]

/-- One prime works simultaneously for all bases sharing these dimension, height and promise
bounds. Its size meets the V2 modulus cap whenever U^16 does. -/
theorem uniform_prime {m b R Y G U L : ℕ} (hu : 256 ≤ U) (hm : m ≤ U) (hb : b ≤ U)
    (hr : R ≤ U) (hy : Y ≤ U) (hg : G ≤ U) (hcap : U^16 ≤ 2^(8*L)) :
    ∃ q : ℕ, q.Prime ∧ modulusEnvelope m b R Y G < q ∧ q ≤ 2^(8*L) := by
  have hpos : modulusEnvelope m b R Y G ≠ 0 := by
    unfold modulusEnvelope
    dsimp only
    omega
  obtain ⟨q,hp,hl,hh⟩ := Nat.exists_prime_lt_and_le_two_mul _ hpos
  exact ⟨q,hp,hl,hh.trans ((Nat.mul_le_mul_left 2
    (envelope_le hm hb hr hy hg)).trans ((envelope_polynomial hu).trans hcap))⟩

open OpenProblems.HighSparkGraphCompiler OpenProblems.HighSparkGapSVP_V2

/-- Apply the square-source compiler in any positive dimension. -/
private theorem square_compile {Φ : Type*} [Fintype Φ] {m q b R Y L : ℕ}
    [Fact (Nat.Prime q)] (hm : 0 < m) (hq : 256 ≤ q) (hΦ : Fintype.card Φ < 2^m)
    (B : Φ → Matrix (Fin m) (Fin m) ℤ) (invB : ∀ φ, IsUnit (modTransform q (B φ)).det)
    (heightB : ∀ φ i j, (B φ i j).natAbs ≤ b) (sat : Φ → Prop)
    (yes : ∀ φ, sat φ → ∃ x, isNonzeroVec x ∧ l1Norm x ≤ R ∧ l1Norm ((B φ).mulVec x) ≤ Y)
    (no : ∀ φ, ¬sat φ → ∀ x, isNonzeroVec x → L ≤ l1Norm ((B φ).mulVec x))
    (gap : 2*Y < L) :
    let a := 255*m
    let D := a+4*a*Y+2*R+1
    let τ := R+(D+a)*Y
    (1+(D+a)*b)*(2*τ) < q →
      ∃ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
        ∀ φ, let H := graphMatrix q (perturbed D A (B φ))
             hasSparkGt H ((m+1)/2) ∧ (sat φ → isGapSVPYes H τ) ∧ (¬sat φ → isGapSVPNo H (2*τ)) := by
  cases m with
  | zero => omega
  | succ d => exact OpenProblems.HighSparkCoverageCounting.compile_family hq hΦ B invB heightB sat yes no gap

/-- The geometric pipeline from a rectangular family to V2 spark and gap
promises, including selection of a common prime within the bit-length cap. -/
theorem rectangular_to_graph {Φ : Type*} [Fintype Φ] {d r b R Y G U L : ℕ}
    (B : Φ → Matrix (Fin r) (Fin d) ℤ) (sat : Φ → Prop)
    (heightB : ∀ φ i j, ((B φ) i j).natAbs ≤ b)
    (yes : ∀ φ, sat φ → ∃ x, isNonzeroVec x ∧ l1Norm x ≤ R ∧ l1Norm ((B φ).mulVec x) ≤ Y)
    (no : ∀ φ, ¬sat φ → ∀ x, isNonzeroVec x → G ≤ l1Norm ((B φ).mulVec x))
    (hgap : 2*Y < G) (hpos : 0 < d+r) (hΦ : Fintype.card Φ < 2^(d+r))
    (hu : 256 ≤ U) (hm : d+r ≤ U) (hb : b ≤ U) (hr : R ≤ U) (hy : Y ≤ U) (hg : G ≤ U)
    (hcap : U^16 ≤ 2^(8*L)) :
    let K := 2*R+1
    let T := (1+K*b)*(K*G)+1
    let Y' := R+K*Y
    let a := 255*(d+r)
    let D := a+4*a*Y'+2*R+1
    let τ := R+(D+a)*Y'
    ∃ q : ℕ, q.Prime ∧ 2*τ < q ∧ q ≤ 2^(8*L) ∧
      ∃ A : Matrix (Fin (d+r)) (Fin (d+r)) ℤ, (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
        ∀ φ, let H := graphMatrix q (perturbed D A (complete (B φ) K T))
             hasSparkGt H ((d+r+1)/2) ∧ (sat φ → isGapSVPYes H τ) ∧ (¬sat φ → isGapSVPNo H (2*τ)) := by
  intro K T Y' a D τ
  obtain ⟨q,hprime,he,hqc⟩ := uniform_prime hu hm hb hr hy hg hcap
  let _ : Fact (Nat.Prime q) := ⟨hprime⟩
  have henv : modulusEnvelope (d+r) b R Y G = 256+T+(1+(D+a)*(1+K*b+T))*(2*τ) := by
    dsimp [modulusEnvelope,K,T,Y',a,D,τ]
    ring
  rw [henv] at he
  have hT : T < q := by omega
  have hq : 256 ≤ q := by omega
  obtain ⟨gap, rest⟩ := complete_family B sat heightB yes no hgap hT
  have hbound : (1+(D+a)*T)*(2*τ) < q := by
    apply lt_of_le_of_lt _ (show (1+(D+a)*(1+K*b+T))*(2*τ) < q by omega)
    gcongr
    omega
  have hτ : 2*τ ≤ (1+(D+a)*T)*(2*τ) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨q,hprime,lt_of_le_of_lt hτ hbound,hqc,
    square_compile hpos hq hΦ (fun φ => complete (B φ) K T) (fun φ => (rest φ).1)
      (fun φ => (rest φ).2.1) sat (fun φ => (rest φ).2.2.1) (fun φ => (rest φ).2.2.2)
      gap hbound⟩

end OpenProblems.RectangularGapCompletion
