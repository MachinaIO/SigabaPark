import Definitions.Def_BoundedHighSparkMixing

namespace OpenProblems.HighSparkGraphWires

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGraphCompiler

/-- An extension retains the numerical value of every source wire on every input. -/
private def Preserves {I q s t : ℕ} (w : SmallConstWires I s) (v : SmallConstWires I t) :=
  ∃ lift : Fin s → Fin t, ∀ (x : Fin I → ZMod q) i, evalWires v x (lift i) = evalWires w x i

/-- Build constant wires 0 through a+1 once for the entire mixer. -/
private theorem alphabet {I q s : ℕ} (w : SmallConstWires I s) (a : ℕ) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin (a+2) → Fin t),
      t = s+(a+2) ∧ Preserves (q:=q) w v ∧
      ∀ (x : Fin I → ZMod q) i, evalWires v x (o i) = (i.val : ZMod q) := by
  induction a with
  | zero =>
    let v := (w.snoc .const0).snoc .const1
    let o (i : Fin 2) := if i=0 then (Fin.last s).castSucc else Fin.last (s+1)
    refine ⟨s+2,v,o,rfl,⟨fun i => i.castSucc.castSucc, fun x i => by simp [v,evalWires]⟩,?_⟩
    intro x i
    fin_cases i <;> simp [o,v,evalWires]
  | succ a ih =>
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ := ih
    let v' := v.snoc (.add (o (Fin.last (a+1))) (o ⟨1,by omega⟩))
    refine ⟨t+1,v',Fin.snoc (fun i => (o i).castSucc) (Fin.last t),by omega,
      ⟨fun i => (lift i).castSucc,fun x i => by simp [v',evalWires,hl]⟩,?_⟩
    intro x i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [v',evalWires,ho]; ring
    · simp [v',evalWires,ho]

/-- A residue below 2^L needs exactly two new wires per bit given a zero and a one wire. -/
private theorem binary {I q s : ℕ} (w : SmallConstWires I s) (zero one : Fin s)
    (h0 : ∀ x : Fin I → ZMod q, evalWires w x zero = 0)
    (h1 : ∀ x : Fin I → ZMod q, evalWires w x one = 1)
    (L A : ℕ) (h : A < 2^L) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin t), t = s+2*L ∧ Preserves (q:=q) w v ∧
      ∀ x : Fin I → ZMod q, evalWires v x o = (A:ZMod q) := by
  induction L generalizing A with
  | zero =>
    have he : A=0 := by simpa using h
    exact ⟨s,w,zero,by simp,⟨id, by simp⟩, by simpa [he] using h0⟩
  | succ L ih =>
    have hh : A/2 < 2^L := by rw [pow_succ] at h; omega
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ := ih (A/2) hh
    let dbl := v.snoc (.add o o)
    let bit := if A%2=0 then zero else one
    let v' := dbl.snoc (.add (Fin.last t) (lift bit).castSucc)
    refine ⟨t+2,v',Fin.last (t+1),by omega,
      ⟨fun i => (lift i).castSucc.castSucc,by intros; simp [v',dbl,evalWires,hl]⟩,?_⟩
    intro x
    by_cases hb : A%2=0
    · have he : A/2+A/2=A := by omega
      simpa [v',dbl,bit,hb,evalWires,hl,ho,h0] using congrArg (fun a : ℕ => (a:ZMod q)) he
    · have he : A/2+A/2+1=A := by omega
      simpa [v',dbl,bit,hb,evalWires,hl,ho,h1] using congrArg (fun a : ℕ => (a:ZMod q)) he

/-- Append a dot product to one existing accumulator wire. -/
private theorem dot {I q s : ℕ} (w : SmallConstWires I s) (seed : Fin s)
    (m : ℕ) (p r : Fin m → Fin s) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin t), t=s+2*m ∧ Preserves (q:=q) w v ∧
      ∀ x : Fin I → ZMod q, evalWires v x o =
        evalWires w x seed + ∑ k, evalWires w x (p k)*evalWires w x (r k) := by
  induction m with
  | zero => exact ⟨s,w,seed,by simp,⟨id,by simp⟩,by simp⟩
  | succ m ih =>
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ := ih (fun k => p k.castSucc) (fun k => r k.castSucc)
    let mul := v.snoc (.mul (lift (p (Fin.last m))) (lift (r (Fin.last m))))
    let v' := mul.snoc (.add o.castSucc (Fin.last t))
    refine ⟨t+2,v',Fin.last (t+1),by omega,
      ⟨fun i => (lift i).castSucc.castSucc,by intros; simp [v',mul,evalWires,hl]⟩,?_⟩
    intro x
    rw [Fin.sum_univ_castSucc]
    simp [v',mul,evalWires,hl,ho,add_assoc]

/-- For each output wire, compute initial product, dot product, and final subtraction. -/
private theorem entries {I q s : ℕ} (w : SmallConstWires I s) (zero : Fin s)
    (m N : ℕ) (a b : Fin N → Fin s) (p r : Fin N → Fin m → Fin s) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin N → Fin t),
      t=s+N*(2*m+2) ∧ Preserves (q:=q) w v ∧
      ∀ (x : Fin I → ZMod q) j, evalWires v x (o j) =
        evalWires w x zero - (evalWires w x (a j)*evalWires w x (b j) +
        ∑ k, evalWires w x (p j k)*evalWires w x (r j k)) := by
  induction N with
  | zero => exact ⟨s,w,Fin.elim0,by simp,⟨id,by simp⟩,fun _ i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ := ih (fun j => a j.castSucc) (fun j => b j.castSucc)
      (fun j => p j.castSucc) (fun j => r j.castSucc)
    let j := Fin.last N
    let seed := v.snoc (.mul (lift (a j)) (lift (b j)))
    obtain ⟨z,f,g,hz,⟨lf,hf⟩,hg⟩ := dot (q:=q) seed (Fin.last t) m
      (fun k => (lift (p j k)).castSucc) (fun k => (lift (r j k)).castSucc)
    let v' := f.snoc (.sub (lf (lift zero).castSucc) g)
    let ptr (i : Fin N) := (lf (o i).castSucc).castSucc
    refine ⟨z+1,v',Fin.snoc ptr (Fin.last z),?_,
      ⟨fun i => (lf (lift i).castSucc).castSucc,?_⟩,?_⟩
    · rw [Nat.succ_mul]; omega
    · intros; simp [v',seed,evalWires,hf,hl]
    · intro x k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [v',seed,j,evalWires,hg,hf,hl]
      · simp [v',seed,ptr,evalWires,hf,hl,ho]

private theorem flat_equiv {N m : ℕ} (i : Fin N) (j : Fin m) :
    flatIdx i j = finProdFinEquiv (i,j) := by
  apply Fin.ext
  change i.val*m+j.val = j.val + m*i.val
  ac_rfl

/-- The graph of a bounded mixer uses a shared 256-entry alphabet, two wires per scale
bit and 2m+2 arithmetic operations for each of its m² top-block entries. -/
theorem graph_circuit {n c q m s scale L : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : ThreeCNF n c → Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j < 256)
    (hscale : scale % q < 2^L)
    (src : isSmallConstCircuitReduction s (fun φ => modTransform q (B φ))) :
    isSmallConstCircuitReduction (s+256+2*L+(m*m)*(2*m+2))
      (fun φ => graphMatrix q (perturbed scale A (B φ))) := by
  obtain ⟨S,hS⟩ := src
  obtain ⟨t,v,table,ht,⟨ls,hs⟩,tab⟩ := alphabet (q:=q) S.wires 254
  obtain ⟨u,f,D,hu,⟨lf,hf⟩,hD⟩ :=
    binary v (table 0) (table 1) (by simpa using fun x => tab x 0)
      (by simpa using fun x => tab x 1) L (scale%q) hscale
  let val (i j : Fin m) : Fin 256 := ⟨(A i j).toNat, by have := hA i j; omega⟩
  let srcWire (i j : Fin m) := lf (ls (S.outputs (flatIdx i j)))
  let matWire (i j : Fin m) := lf (table (val i j))
  let sq := finProdFinEquiv (m:=m) (n:=m)
  let row (p : Fin (m*m)) := (sq.symm p).2
  let col (p : Fin (m*m)) := (sq.symm p).1
  obtain ⟨z,g,top,hz,⟨lg,hg⟩,hTop⟩ :=
    entries (q:=q) f (lf (table 0)) m (m*m) (fun _ => D)
      (fun p => srcWire (row p) (col p)) (fun p k => matWire (row p) k) (fun p k => srcWire k (col p))
  have hsval (φ : ThreeCNF n c) (i j : Fin m) :
      evalWires f (encodeCNF φ) (srcWire i j) = ((B φ i j : ℤ) : ZMod q) := by
    simpa [srcWire,hf,hs,evalSmallConstCircuit,modTransform] using (hS φ i j).symm
  have haval (φ : ThreeCNF n c) (i j : Fin m) :
      evalWires f (encodeCNF φ) (matWire i j) = ((A i j : ℤ) : ZMod q) := by
    have hi : ((A i j).toNat : ℤ) = A i j := Int.toNat_of_nonneg (hA i j).1
    simp only [matWire,hf,tab,val]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod q)) hi
  let chooseWire (i : Fin (m+m)) (j : Fin m) : Fin z := Fin.addCases
    (fun k : Fin m => top (sq (k,j))) (fun k : Fin m => lg (lf (table (if k=j then 1 else 0)))) i
  let big := finProdFinEquiv (m:=m+m) (n:=m)
  let outs (p : Fin ((m+m)*m)) := chooseWire (big.symm p).1 (big.symm p).2
  have heq : z = s+256+2*L+(m*m)*(2*m+2) := by omega
  rw [← heq]
  refine ⟨⟨g,outs⟩,?_⟩
  intro φ i j
  rw [flat_equiv]
  change _ = evalWires g (encodeCNF φ) (chooseWire _ _)
  simp only [big, Equiv.symm_apply_apply]
  refine Fin.addCases (motive := fun i => graphMatrix q (perturbed scale A (B φ)) i j =
    evalWires g (encodeCNF φ) (chooseWire i j)) ?_ ?_ i
  · intro k
    have ent : perturbed scale A (B φ) j k = (scale:ℤ)*B φ j k + ∑ h, A j h*B φ h k := by
      unfold perturbed
      rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply]
      rfl
    simp only [chooseWire, Fin.addCases_left, graphMatrix, checks, Fin.append_left, ent, hTop]
    simp [row,col,hsval,haval,hf,tab,hD, ZMod.natCast_mod]
  · intro k
    by_cases h : k=j <;>
      simp only [chooseWire, Fin.addCases_right, graphMatrix,checks,Fin.append_right, hg,hf,tab,h,
        ite_true,ite_false] <;> simp

/-- Diagonal multiplier in the graph embedding. -/
def mixScale (m R Y : ℕ) := 255*m + 4*(255*m)*Y + 2*R + 1

/-- YES radius after the bounded perturbation. -/
def radius (m R Y : ℕ) := R + (mixScale m R Y + 255*m)*Y

/-- The number of gates in the compiled graph circuit. -/
def wireCount (s m L : ℕ) := s + 256 + 2*L + (m*m)*(2*m+2)

/-- Sufficient finite data for an ordinary integer-basis SAT reduction that compiles to the
full V2 reduction. The rank is rankPred+1. A single mixer need only handle the image of
the source maps, permitting distinct formulas to share a basis. -/
structure BoundedBasis (n c : ℕ) where
  rankPred : ℕ
  q : ℕ
  entryBound : ℕ
  coefficientBound : ℕ
  yesBound : ℕ
  noBound : ℕ
  gates : ℕ
  scaleBits : ℕ
  basis : ThreeCNF n c → Matrix (Fin (rankPred+1)) (Fin (rankPred+1)) ℤ
  prime : q.Prime
  alphabet : 256 ≤ q
  modulus : q ≤ 2^(8*(n+c+1))
  rank_lower : n ≤ rankPred+1
  family_size : (Finset.univ.image basis).card < 2^(rankPred+1)
  invertible : ∀ φ, IsUnit (modTransform q (basis φ)).det
  height : ∀ φ i j, (basis φ i j).natAbs ≤ entryBound
  yes : ∀ φ, isSatCNF φ → ∃ z, isNonzeroVec z ∧ l1Norm z ≤ coefficientBound ∧
    l1Norm ((basis φ).mulVec z) ≤ yesBound
  no : ∀ φ, ¬isSatCNF φ → ∀ z, isNonzeroVec z → noBound ≤ l1Norm ((basis φ).mulVec z)
  gap : 2*yesBound < noBound
  no_wrap : (1+(mixScale (rankPred+1) coefficientBound yesBound + 255*(rankPred+1))*entryBound)
    * (2*radius (rankPred+1) coefficientBound yesBound) < q
  scale_bits : mixScale (rankPred+1) coefficientBound yesBound % q < 2^scaleBits
  circuit : isSmallConstCircuitReduction gates (fun φ => modTransform q (basis φ))
  cost : wireCount gates (rankPred+1) scaleBits ≤ 64*(n+c+1)^4

/-- A simple sufficient cubic rank and source-gate bound. A field-residue representation of
the scale always needs at most 8p bits when the modulus respects the V2 bound. -/
theorem budget_of_cubic {p s m L : ℕ} (hp : 4 ≤ p) (hm : 0 < m) (hL : L ≤ 8*p)
    (hs : s ≤ 16*p^4) (hc : m^3 ≤ 8*p^4) : wireCount s m L ≤ 64*p^4 := by
  have hm2 := Nat.mul_le_mul_left (m*m) (show 2*m+2 ≤ 4*m by omega)
  have hp4 : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h := Nat.mul_le_mul hp hp
  have h' := Nat.mul_le_mul_left p hp
  unfold wireCount
  nlinarith

/-- A full-family cardinality bound can replace the potentially smaller image bound. -/
theorem image_bound_of_card {n c m d : ℕ}
    (B : ThreeCNF n c → Matrix (Fin m) (Fin m) ℤ)
    (h : (2*n)^(3*c) < 2^d) : (Finset.univ.image B).card < 2^d := by
  have hc : Fintype.card (ThreeCNF n c) = (2*n)^(3*c) := by
    simp [ThreeCNF, ← pow_mul, Nat.mul_comm]
  exact lt_of_le_of_lt Finset.card_image_le (by simpa [hc] using h)

end OpenProblems.HighSparkGraphWires
