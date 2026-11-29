import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

namespace OpenProblems.BinaryKernelLift

theorem integer_distance {m n D : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (hd : ∀ v : Fin n → ZMod 2, v ≠ 0 →
      (B.map (Int.castRingHom (ZMod 2))).mulVec v = 0 → D ≤ hammingWeightModQ v)
    (x : Fin n → ℤ) (hx : isNonzeroVec x) (hB : B.mulVec x = 0) :
    D ≤ l1Norm x := by
  generalize hn : l1Norm x = w
  induction w using Nat.strong_induction_on generalizing x with
  | ind w ih =>
    let v : Fin n → ZMod 2 := fun j => (x j : ZMod 2)
    by_cases hv : v = 0
    · have he (j : Fin n) : (2:ℤ) ∣ x j := by
        have hj := congrFun hv j
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj
      let y : Fin n → ℤ := fun j => x j / 2
      have hy (j : Fin n) : x j = 2*y j := by
        obtain ⟨k,hk⟩ := he j
        dsimp [y]
        omega
      have ey : x = (2:ℤ) • y := by funext j; exact hy j
      have hyn : isNonzeroVec y := by
        obtain ⟨j,hj⟩ := hx
        exact ⟨j,fun h => hj (by rw [hy j,h]; ring)⟩
      have hyB : B.mulVec y = 0 := by
        rw [ey, Matrix.mulVec_smul] at hB
        funext i
        have hbi := congrFun hB i
        change 2 * B.mulVec y i = 0 at hbi
        change B.mulVec y i = 0
        omega
      have hnorm : w = 2*l1Norm y := by
        rw [← hn, ey]
        simp [l1Norm,Pi.smul_apply,Int.natAbs_mul,Finset.mul_sum]
      have hp : 0 < l1Norm y := by
        obtain ⟨j,hj⟩ := hyn
        exact lt_of_lt_of_le (Int.natAbs_pos.mpr hj)
          (Finset.single_le_sum (f:=fun i => (y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact (ih (l1Norm y) (by omega) y hyn hyB rfl).trans (by omega)
    · have hmod : (B.map (Int.castRingHom (ZMod 2))).mulVec v = 0 := by
        funext i
        have he := congrArg (fun z : ℤ => (z : ZMod 2)) (congrFun hB i)
        simpa [Matrix.mulVec,dotProduct, v,Matrix.map_apply] using he
      refine (hd v hv hmod).trans ?_
      rw [← hn]
      unfold hammingWeightModQ l1Norm
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro j _
      split_ifs with hj
      · exact Int.natAbs_pos.mpr (fun h => hj (by simp [v,h]))
      · exact Nat.zero_le _


/-- Append an integral identity block above D times the source checks. -/
def penalized {m n : ℕ} (D : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (n+m)) (Fin n) ℤ :=
  fun i j => Fin.append (fun t => if t = j then (1 : ℤ) else 0) (fun t => (D : ℤ)*B t j) i

theorem action {m n : ℕ} (D : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    (penalized D B).mulVec x = Fin.append x ((D : ℤ) • B.mulVec x) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    change (∑ j, penalized D B (Fin.castAdd m i) j * x j) = Fin.append _ _ _
    simp [penalized, Fin.append_left, ite_mul]
  | right i =>
    change (∑ j, penalized D B (Fin.natAdd n i) j * x j) = Fin.append _ _ _
    simp only [penalized, Fin.append_right, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]

theorem norm_action {m n : ℕ} (D : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    l1Norm ((penalized D B).mulVec x) = l1Norm x + D*l1Norm (B.mulVec x) := by
  rw [action]
  simp [l1Norm,Fin.sum_univ_add,Int.natAbs_mul,Finset.mul_sum]

theorem height {m n D b : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (hb : ∀ i j, (B i j).natAbs ≤ b) :
    ∀ i j, ((penalized D B) i j).natAbs ≤ max 1 (D*b) := by
  intro i j
  induction i using Fin.addCases with
  | left i =>
    simp only [penalized, Fin.append_left]
    split <;> simp
  | right i =>
    simp only [penalized, Fin.append_right, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ (hb i j)).trans (le_max_right _ _)

/-- Three pairwise equality checks modulo two; the same integer check matrix is nonsingular. -/
def triangle : Matrix (Fin 3) (Fin 3) ℤ := !![1,1,0; 1,0,1; 0,1,1]

theorem triangle_nonlift :
    let v : Fin 3 → ZMod 2 := fun _ => 1
    v ≠ 0 ∧ (triangle.map (Int.castRingHom (ZMod 2))).mulVec v = 0 ∧
      triangle.det = -2 ∧ ∀ x : Fin 3 → ℤ, triangle.mulVec x = 0 → x = 0 := by
  intro v
  have hd : triangle.det = -2 := by norm_num [triangle, Matrix.det_fin_three]
  refine ⟨fun h => one_ne_zero (congrFun h 0), ?_, hd, ?_⟩
  · funext i
    fin_cases i <;> decide
  · exact fun _ hx => Matrix.eq_zero_of_mulVec_eq_zero (by omega) hx

private theorem scale_wires {u S q : ℕ} (base : SmallConstWires u S) (coeff : Fin S)
    (t : ℕ) (entry : Fin t → Fin S) :
    ∃ (w : SmallConstWires u (S+t)) (out : Fin t → Fin (S+t)),
      (∀ x i, evalWires w (q:=q) x (i.castAdd t) = evalWires base x i) ∧
      ∀ (x : Fin u → ZMod q) j, evalWires w x (out j) = evalWires base x coeff * evalWires base x (entry j) := by
  induction t with
  | zero =>
    exact ⟨base, Fin.elim0, fun _ _ => rfl, fun _ j => j.elim0⟩
  | succ t ih =>
    obtain ⟨prev, old, hp, ho⟩ := ih (fun j => entry j.castSucc)
    let w := prev.snoc (.mul (coeff.castAdd t) ((entry (Fin.last t)).castAdd t))
    let out := Fin.snoc (α:=fun _ => Fin (S+t+1)) (fun j => (old j).castSucc) (Fin.last (S+t))
    refine ⟨w,out,?_,?_⟩
    · intro x i
      rw [← Fin.castSucc_castAdd]
      simpa only [w, evalWires, Fin.snoc_castSucc] using hp x i
    · intro x j
      induction j using Fin.lastCases <;>
        simp only [out, w, Fin.snoc_last, Fin.snoc_castSucc, evalWires, ho, hp]

private theorem flat_eq {r n : ℕ} (i : Fin r) (j : Fin n) :
    flatIdx i j = finProdFinEquiv (i,j) := by
  apply Fin.ext
  simp [flatIdx, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

/-- Given an existing coefficient wire for D and sources for all B entries,
one multiplication per source entry and two constant wires yield the entire
flattened penalized matrix. -/
theorem compile_penalty {u S q m n D : ℕ} {Φ : Type*}
    (data : Φ → Fin u → ZMod q) (B : Φ → Matrix (Fin m) (Fin n) ℤ)
    (base : SmallConstWires u S) (coeff : Fin S) (entry : Fin m → Fin n → Fin S)
    (hd : ∀ φ, evalWires base (data φ) coeff = (D : ZMod q))
    (hb : ∀ φ i j, evalWires base (data φ) (entry i j) = (B φ i j : ZMod q)) :
    ∃ circ : SmallConstCircuit u ((n+m)*n) (S+m*n+2),
      ∀ φ i j, evalSmallConstCircuit circ (data φ) (flatIdx i j) =
        (penalized D (B φ) i j : ZMod q) := by
  let idx := fun t : Fin (m*n) => entry (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  obtain ⟨w,out,_,ho⟩ := scale_wires (q:=q) base coeff (m*n) idx
  let pad := (w.snoc .const0).snoc .const1
  let top := fun i j : Fin n => if i = j then Fin.last (S+m*n+1) else (Fin.last (S+m*n)).castSucc
  let lower := fun (i : Fin m) (j : Fin n) => (out (finProdFinEquiv (i,j))).castSucc.castSucc
  let ptr := fun t : Fin ((n+m)*n) => (Fin.append top lower) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine ⟨⟨pad,ptr⟩,?_⟩
  intro φ i j
  simp only [evalSmallConstCircuit, flat_eq, ptr, Equiv.symm_apply_apply]
  induction i using Fin.addCases with
  | left i =>
    simp only [penalized, Fin.append_left, top]
    split <;> simp only [pad, evalWires, Fin.snoc_last, Fin.snoc_castSucc, Int.cast_one, Int.cast_zero]
  | right i =>
    simp only [penalized, Fin.append_right, lower, pad, evalWires, Fin.snoc_castSucc, ho,
      hd, idx, Equiv.symm_apply_apply, hb, Int.cast_mul, Int.cast_natCast]

private theorem coefficient_wires {u S q : ℕ} (base : SmallConstWires u S) (D : ℕ) :
    ∃ (s : ℕ) (w : SmallConstWires u (S+s)) (keep : Fin S → Fin (S+s)) (one val : Fin (S+s)),
      s ≤ 2*(D.log2+1) ∧
      (∀ x i, evalWires w (q:=q) x (keep i) = evalWires base x i) ∧
      (∀ x, evalWires w (q:=q) x one = 1) ∧
      ∀ x, evalWires w (q:=q) x val = (D : ZMod q) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hD : 2 ≤ D
    · obtain ⟨s,w,keep,one,val,hs,hkeep,hone,hval⟩ := ih (D/2) (by omega)
      let dbl := w.snoc (.add val val)
      let next := dbl.snoc (.add (Fin.last (S+s)) one.castSucc)
      let o := if D%2=0 then (Fin.last (S+s)).castSucc else Fin.last (S+s+1)
      refine ⟨s+2,next,fun i => (keep i).castSucc.castSucc,one.castSucc.castSucc,o,?_,?_,?_,?_⟩
      · rw [Nat.log2_def D, ite_eq_left hD]; omega
      · intro x i
        simpa only [next, dbl, evalWires, Fin.snoc_castSucc] using hkeep x i
      · intro x
        simpa only [next, dbl, evalWires, Fin.snoc_castSucc] using hone x
      · intro x
        by_cases hbit : D%2=0
        · have h : D/2+D/2=D := by omega
          simpa only [o,ite_eq_left hbit,next,dbl,evalWires,Fin.snoc_castSucc,Fin.snoc_last,hval,← Nat.cast_add]
            using congrArg (fun n : ℕ => (n : ZMod q)) h
        · have h : D/2+D/2+1=D := by omega
          simp only [o,ite_eq_right hbit,next,dbl,evalWires,Fin.snoc_castSucc,Fin.snoc_last,hval,hone]
          exact_mod_cast (congrArg (fun n : ℕ => (n : ZMod q)) h)
    · let pad := (base.snoc .const0).snoc .const1
      refine ⟨2,pad,fun i => i.castSucc.castSucc,Fin.last (S+1),
        if D=0 then (Fin.last S).castSucc else Fin.last (S+1),by omega,?_,?_,?_⟩
      · intro x i; simp only [pad, evalWires, Fin.snoc_castSucc]
      · intro x; simp only [pad, evalWires, Fin.snoc_last]
      · intro x
        interval_cases D <;> simp only [pad,evalWires,Fin.snoc_castSucc,Fin.snoc_last, ↓reduceIte,
          Nat.cast_zero,Nat.cast_one, Nat.one_ne_zero]

/-- Starting with wires computing B, the full penalty matrix costs at most
mn + 2(log₂ D + 1) + 2 extra small-constant gates, including synthesis of D. -/
theorem compile_penalty_from_entries {u S q m n D : ℕ} {Φ : Type*}
    (data : Φ → Fin u → ZMod q) (B : Φ → Matrix (Fin m) (Fin n) ℤ)
    (base : SmallConstWires u S) (entry : Fin m → Fin n → Fin S)
    (hb : ∀ φ i j, evalWires base (data φ) (entry i j) = (B φ i j : ZMod q)) :
    ∃ size, size ≤ S+m*n+2*(D.log2+1)+2 ∧
      ∃ circ : SmallConstCircuit u ((n+m)*n) size,
        ∀ φ i j, evalSmallConstCircuit circ (data φ) (flatIdx i j) =
          (penalized D (B φ) i j : ZMod q) := by
  obtain ⟨s,w,keep,_,val,hs,hk,_,hv⟩ := coefficient_wires (q:=q) base D
  exact ⟨S+s+m*n+2, by omega,
    compile_penalty data B w val (fun i j => keep (entry i j))
      (fun φ => hv (data φ)) (fun φ i j => (hk _ _).trans (hb φ i j))⟩

end OpenProblems.BinaryKernelLift
