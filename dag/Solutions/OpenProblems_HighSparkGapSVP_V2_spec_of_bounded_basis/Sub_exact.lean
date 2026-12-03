import Definitions.Def_HighSparkBasisWires

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler
open OpenProblems.HighSparkGraphWires OpenProblems.HighSparkCoverageCounting

theorem solution (n c : ℕ) (hn : 0 < n) (src : BoundedBasis n c) :
    let m := src.rankPred+1
    let scale := mixScale m src.coefficientBound src.yesBound
    let τ := radius m src.coefficientBound src.yesBound
    ∃ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
      isPolyBitHighSparkSpec n c src.q (m+m) m τ (2*τ) ((m+1)/2)
        (wireCount src.gates m src.scaleBits)
        (fun φ => graphMatrix src.q (perturbed scale A (src.basis φ))) := by
  classical
  intro m scale τ
  let _ : Fact src.q.Prime := ⟨src.prime⟩
  let B := src.basis
  let image := Finset.univ.image B
  let idx (φ : ThreeCNF n c) : ↥image := ⟨B φ,Finset.mem_image.mpr ⟨φ,Finset.mem_univ _,rfl⟩⟩
  have hrepr (v : ↥image) : ∃ φ, B φ = v.val := by
    obtain ⟨φ,_,he⟩ := Finset.mem_image.mp v.property
    exact ⟨φ,he⟩
  let sat (v : ↥image) := ∃ φ : ThreeCNF n c, B φ = v.val ∧ isSatCNF φ
  have hsize : Fintype.card ↥image < 2^(src.rankPred+1) := by
    simpa [image,B] using src.family_size
  have hi (v : ↥image) : IsUnit (modTransform src.q v.val).det := by
    obtain ⟨φ,he⟩ := hrepr v
    rw [← he]; exact src.invertible φ
  have hh (v : ↥image) (i j) : (v.val i j).natAbs ≤ src.entryBound := by
    obtain ⟨φ,he⟩ := hrepr v
    rw [← he]; exact src.height φ i j
  have hy (v : ↥image) (h : sat v) : ∃ z, isNonzeroVec z ∧ l1Norm z ≤ src.coefficientBound ∧
      l1Norm (v.val.mulVec z) ≤ src.yesBound := by
    obtain ⟨φ,he,hφ⟩ := h
    rw [← he]; exact src.yes φ hφ
  have hno (v : ↥image) (h : ¬sat v) (z) (hz : isNonzeroVec z) :
      src.noBound ≤ l1Norm (v.val.mulVec z) := by
    obtain ⟨φ,he⟩ := hrepr v
    rw [← he]
    exact src.no φ (fun hφ => h ⟨φ,he,hφ⟩) z hz
  obtain ⟨A,hA,hprom⟩ := compile_family src.alphabet hsize (fun v : ↥image => v.val)
    hi hh sat hy hno src.gap src.no_wrap
  have hp (φ : ThreeCNF n c) : let H := graphMatrix src.q (perturbed scale A (B φ))
      hasSparkGt H ((m+1)/2) ∧ (isSatCNF φ → isGapSVPYes H τ) ∧
        (¬isSatCNF φ → isGapSVPNo H (2*τ)) := by
    obtain ⟨hs,hy,hn'⟩ := hprom (idx φ)
    refine ⟨hs,fun h => hy ⟨φ,rfl,h⟩,?_⟩
    intro hφ
    apply hn'
    rintro ⟨ψ,he,hψ⟩
    obtain ⟨z,hz,_,hzy⟩ := src.yes ψ hψ
    have hu := src.no φ hφ z hz
    change B ψ = B φ at he
    change l1Norm ((B ψ).mulVec z) ≤ _ at hzy
    change _ ≤ l1Norm ((B φ).mulVec z) at hu
    rw [he] at hzy
    have hg := src.gap
    omega
  let φ0 : ThreeCNF n c := fun _ _ => (⟨0,by omega⟩,true)
  have hy0 : isSatCNF φ0 := ⟨fun _ => true,fun _ => ⟨0,rfl⟩⟩
  obtain ⟨z,⟨i,hi'⟩,hR,_⟩ := src.yes φ0 hy0
  have hmass : (z i).natAbs ≤ l1Norm z := Finset.single_le_sum (f:=fun j => (z j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hcoef : 0 < src.coefficientBound := lt_of_lt_of_le (Int.natAbs_pos.mpr hi') (hmass.trans hR)
  have hb : 0 < src.entryBound := by
    by_contra! hb
    have zero : modTransform src.q (B φ0) = 0 := by
      ext i j
      have h := src.height φ0 i j
      have z : B φ0 i j = 0 := Int.natAbs_eq_zero.mp (by change (src.basis φ0 i j).natAbs = 0; omega)
      simp [modTransform,z]
    have h := hi (idx φ0)
    change IsUnit (modTransform src.q (B φ0)).det at h
    rw [zero, Matrix.det_zero] at h
    exact not_isUnit_zero h
  have hτ : 0 < τ := by dsimp [τ,radius]; omega
  have hw : (1+(scale+255*m)*src.entryBound)*(2*τ) < src.q := src.no_wrap
  have hgt : 2*τ < src.q := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hw
  have hmq : m < src.q := by
    have hb' := Nat.le_mul_of_pos_right (scale+255*m) hb
    have hw' := Nat.le_mul_of_pos_right (1+(scale+255*m)*src.entryBound) (show 0 < 2*τ by omega)
    omega
  have hdim : m+m ≤ 64*(n+c+1)^2 := by
    let P := n+c+1
    have hcost : src.gates+256+2*src.scaleBits+(m*m)*(2*m+2) ≤ 64*P^4 := src.cost
    have hmm := Nat.le_mul_of_pos_right (m*m) (show 0 < 2*m+2 by omega)
    have hs : m^2 ≤ (8*P^2)^2 := by nlinarith
    have hm := (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp hs
    change m+m ≤ 64*P^2
    omega
  exact ⟨A,hA,src.prime,src.modulus,src.rank_lower,by omega,hdim,src.cost,hτ,le_rfl,hgt,
    by omega,by omega,graph_circuit A src.basis hA src.scale_bits src.circuit,hp⟩
