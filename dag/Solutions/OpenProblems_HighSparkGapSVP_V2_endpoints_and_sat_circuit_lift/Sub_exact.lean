import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2
namespace OpenProblems.HighSparkGapSVP_V2.Geometry

private theorem moment_spark {N k q m : ℕ} [Fact q.Prime]
    (x a : Fin N → ZMod q) (hx : Function.Injective x) (ha : ∀ i, a i ≠ 0)
    (H : Matrix (Fin N) (Fin m) (ZMod q))
    (hcol : ∀ j : Fin k, ∃ t : Fin m, ∀ i, H i t = a i * x i ^ (j:ℕ)) :
    hasSparkGt H k := by
  classical
  intro v hv hker
  by_contra! hsmall
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hcard : s.card ≤ k := hsmall
  let e := (Fintype.equivFin ↥s).symm
  have hsz : Fintype.card ↥s = s.card := Fintype.card_coe _
  let f (i : Fin (Fintype.card ↥s)) := x (e i).val
  let z (i : Fin (Fintype.card ↥s)) := v (e i).val * a (e i).val
  have hf : Function.Injective f := fun i j h => e.injective (Subtype.ext (hx h))
  have hpow (j : Fin (Fintype.card ↥s)) : ∑ i, z i * f i ^ (j:ℕ) = 0 := by
    obtain ⟨t, ht⟩ := hcol ⟨j, by omega⟩
    let g (i : Fin N) := v i * a i * x i ^ (j:ℕ)
    calc
      _ = ∑ i : ↥s, g i.val := e.sum_comp _
      _ = ∑ i ∈ s, g i := (s.sum_attach g)
      _ = ∑ i : Fin N, g i := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi; have hz : v i = 0 := by simpa [s] using hi
        simp [g,hz])
      _ = 0 := by simpa [g, ht, mul_assoc] using hker t
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hpow
  obtain ⟨i, hi⟩ := hv
  have his : i ∈ s := by simpa [s] using hi
  have eqn := congrFun hz (e.symm ⟨i, his⟩)
  simp [z, hi, ha] at eqn

private def radix (B : ℕ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + B * radix B ds

private theorem radix_abs {B : ℕ} (_hB : 0 < B) (ds : List ℤ)
    (h : ∀ d ∈ ds, d.natAbs < B) : (radix B ds).natAbs < B ^ ds.length := by
  induction ds with
  | nil => simp [radix]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    have hx := Nat.mul_le_mul_left B (show (radix B ds).natAbs+1 ≤ B^ds.length by omega)
    have hy := Int.natAbs_add_le d ((B:ℤ)*radix B ds)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hy
    simp only [radix, List.length_cons, pow_succ]
    nlinarith only [hd, hx, hy]

private theorem radix_inj_zero {B : ℕ} (hB : 0 < B) (ds : List ℤ)
    (h : ∀ d ∈ ds, d.natAbs < B) (hz : radix B ds = 0) : ∀ d ∈ ds, d = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hdvd : (B : ℤ) ∣ d := ⟨-radix B ds, by simp only [radix] at hz; linarith⟩
    have hd0 : d = 0 := Int.natAbs_eq_zero.mp
      (Nat.eq_zero_of_dvd_of_lt (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd) hd)
    have ht : radix B ds = 0 := by
      simpa [radix, hd0, Nat.ne_of_gt hB] using hz
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hd0
    · exact ih (fun x hx => h x (by simp [hx])) ht u hu

private def radixBlock (n q B : ℕ) : Matrix (Fin (n*4)) (Fin n) (ZMod q) :=
  Matrix.of fun i j =>
    let p := (finProdFinEquiv (m:=n) (n:=4)).symm i
    if p.1 = j then (B:ZMod q) ^ p.2.val else 0

private theorem block_no {n q B T m : ℕ} (hB : T < B) (hq : B^4 ≤ q)
    (H : Matrix (Fin (n*4)) (Fin m) (ZMod q))
    (hcol : ∀ j : Fin n, ∃ t : Fin m, ∀ i, H i t = radixBlock n q B i j) :
    isGapSVPNo H T := by
  intro w hw hker
  by_contra! hsmall
  have hc (i) : (w i).natAbs < B := lt_of_le_of_lt
    (le_trans (Finset.single_le_sum (f := fun i => (w i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsmall) hB
  let e := finProdFinEquiv (m:=n) (n:=4)
  have hzero (j : Fin n) : ∀ k : Fin 4, w (e (j,k)) = 0 := by
    obtain ⟨t, ht⟩ := hcol j
    have he := (e.sum_comp (fun i => (w i : ZMod q)*H i t)).trans (hker t)
    have entry (a : Fin n) (b : Fin 4) : H (e (a,b)) t = if a = j then (B:ZMod q)^b.val else 0 := by
      simp only [ht, radixBlock, Matrix.of_apply, e, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type] at he
    simp_rw [entry, mul_ite, mul_zero, Finset.sum_ite_irrel] at he
    simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    let d (k : Fin 4) := w (e (j,k))
    let ds := [d 0, d 1, d 2, d 3]
    have hh : ∀ u ∈ ds, u.natAbs < B := by
      intro u hu
      simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact hc _
    have hmod : (radix B ds : ZMod q) = 0 := by
      simp only [Fin.sum_univ_four] at he
      simp [ds, radix, d, e] at he ⊢
      linear_combination he
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
    have hadd := radix_abs (by omega) ds hh
    have hlen : ds.length = 4 := rfl
    rw [hlen] at hadd
    have hz : radix B ds = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
      (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv) (lt_of_lt_of_le hadd hq))
    intro k
    exact radix_inj_zero (by omega) ds hh hz _ (by fin_cases k <;> simp [ds,d])
  obtain ⟨i, hi⟩ := hw
  rcases e.surjective i with ⟨⟨j,k⟩,rfl⟩
  exact hi (hzero j k)

/-- Every admissible formula shape admits both promise endpoints with the same parameters. -/
theorem endpoints (n c : ℕ) (hn : 4 ≤ n) (hcn : n ≤ c) :
    ∃ (q : ℕ) (Y D : Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q)),
      q.Prime ∧ q ≤ 2 ^ (8*(n+c+1)) ∧ 2*(n*4) < q ∧
      hasSparkGt Y n ∧ hasSparkGt D n ∧
      isGapSVPYes Y (n*4) ∧ isGapSVPNo D (2*(n*4)) := by
  classical
  let B := 2^(n+4)
  have hB : 2*(n*4) < B := by
    dsimp [B]; rw [pow_add]; have := Nat.lt_two_pow_self (n:=n); norm_num; omega
  have hBpos : 0 < B := by omega
  obtain ⟨q, hq, hqlo, hqhi⟩ := Nat.exists_prime_lt_and_le_two_mul (B^4) (by positivity)
  have hle : B ≤ B^4 := by simpa using Nat.pow_le_pow_right hBpos (show 1 ≤ 4 by decide)
  have hmax : q ≤ 2 ^ (8*(n+c+1)) := by
    apply hqhi.trans
    calc
      2*B^4 = 2^(4*(n+4)+1) := by rw [pow_succ 2 (4*(n+4)), Nat.mul_comm 4 (n+4), pow_mul, Nat.mul_comm 2 (B^4)]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let x (i : Fin (n*4)) : ZMod q := i.val
  have hx : Function.Injective x := by
    intro i j he
    apply Fin.ext
    have hij := congrArg ZMod.val he
    have hi : i.val < q := by omega
    have hj : j.val < q := by omega
    simpa [x, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hij
  let moment (u : Fin (n*4) → ZMod q) (j : Fin n) := ∑ i, u i * (x i)^(j:ℕ)
  have hdim : Fintype.card (Fin n → ZMod q) < Fintype.card (Fin (n*4) → ZMod q) := by
    simpa [Fintype.card_fun, ZMod.card] using Nat.pow_lt_pow_right hq.one_lt (show n < n*4 by omega)
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt moment hdim
  let g i := u i - v i
  have hg : ∃ i, g i ≠ 0 := by
    by_contra! he
    apply huv
    funext i
    exact sub_eq_zero.mp (he i)
  have hm (j : Fin n) : ∑ i, g i * (x i)^(j:ℕ) = 0 := by
    have := congrFun heq j
    simpa [g, sub_mul, Finset.sum_sub_distrib, moment] using sub_eq_zero.mpr this
  let a i := if g i = 0 then 1 else g i
  have ha i : a i ≠ 0 := by dsimp [a]; split <;> simp_all
  let Y : Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q) :=
    Matrix.of fun i => Fin.addCases (fun (j : Fin n) => a i * (x i)^(j:ℕ)) (fun _ => 0)
  let D : Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q) :=
    Matrix.of fun i => Fin.addCases (fun (j : Fin n) => a i * (x i)^(j:ℕ)) (radixBlock n q B i)
  have hSY : hasSparkGt Y n := moment_spark x a hx ha Y
    (fun j => ⟨Fin.castAdd n j, fun i => by simp [Y]⟩)
  have hSD : hasSparkGt D n := moment_spark x a hx ha D
    (fun j => ⟨Fin.castAdd n j, fun i => by simp [D]⟩)
  have hD : isGapSVPNo D (2*(n*4)) := block_no hB hqlo.le D
    (fun j => ⟨Fin.natAdd n j, fun i => by simp only [D, Matrix.of_apply, Fin.addCases_right]⟩)
  refine ⟨q,Y,D,hq,hmax,by omega,hSY,hSD,?_,hD⟩
  let w (i : Fin (n*4)) : ℤ := if g i = 0 then 0 else 1
  obtain ⟨i,hi⟩ := hg
  refine ⟨w,⟨i,by simp [w,hi]⟩,?_,?_⟩
  · intro j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · calc
        _ = ∑ i, g i * (x i)^(t:ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : g i = 0 <;> simp [Y, w, a, hi]
        _ = 0 := hm t
    · simp only [Y, Matrix.of_apply, Fin.addCases_right, mul_zero, Finset.sum_const_zero]
  · unfold l1Norm
    calc
      _ ≤ ∑ _i : Fin (n*4), 1 := Finset.sum_le_sum (fun i _ => by dsimp [w]; split <;> decide)
      _ = _ := by simp


private def Extends {I q s t : ℕ} (w : SmallConstWires I s) (v : SmallConstWires I t) :=
  ∃ lift : Fin s → Fin t, ∀ (x : Fin I → ZMod q) i, evalWires v x (lift i) = evalWires w x i

private theorem constant_wire {I s q : ℕ} (w : SmallConstWires I s) (L A : ℕ) (h : A < 2^L) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (out : Fin t),
      t ≤ s + 3*L+1 ∧ Extends (q:=q) w v ∧
      ∀ x : Fin I → ZMod q, evalWires v x out = (A:ZMod q) := by
  induction L generalizing A with
  | zero =>
    have ha : A = 0 := by simpa using h
    refine ⟨s+1,w.snoc .const0, Fin.last s, by omega, ⟨Fin.castSucc,?_⟩,?_⟩
    · intros; simp [evalWires]
    · intros; simp [evalWires,ha]
  | succ l ih =>
    have hdiv : A/2 < 2^l := by rw [pow_succ] at h; omega
    obtain ⟨t,v,out,ht,⟨lift,hlift⟩,hout⟩ := ih (A/2) hdiv
    let doubled := v.snoc (.add out out)
    let bit : SmallGate I (t+1) := if A%2=0 then .const0 else .const1
    let withBit := doubled.snoc bit
    let v' := withBit.snoc (.add (Fin.last t).castSucc (Fin.last (t+1)))
    refine ⟨t+3,v',Fin.last (t+2), by omega, ⟨fun i => (lift i).castSucc.castSucc.castSucc,?_⟩,?_⟩
    · intros; simp [v', withBit, doubled, evalWires, hlift]
    · intro x
      by_cases hbit : A%2=0
      · have he : A/2 + A/2 = A := by omega
        simpa [v',withBit,doubled,bit,hbit,evalWires,hout] using congrArg (fun a : ℕ => (a:ZMod q)) he
      · have he : A/2 + A/2+1 = A := by omega
        simpa [v',withBit,doubled,bit,hbit,evalWires,hout] using congrArg (fun a : ℕ => (a:ZMod q)) he

private theorem output_wires {I s q : ℕ} [NeZero q] (w : SmallConstWires I s) (b : Fin s)
    (L : ℕ) (hL : q ≤ 2^L) (p : ℕ) (base diff : Fin p → ZMod q) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin p → Fin t),
      t ≤ s+p*(6*L+4) ∧ Extends (q:=q) w v ∧
      ∀ x j, evalWires v x (o j) = base j + evalWires w x b * diff j := by
  induction p with
  | zero =>
    refine ⟨s,w,Fin.elim0,by simp,⟨id, by simp⟩,?_⟩
    exact fun _ j => Fin.elim0 j
  | succ p ih =>
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ :=
      ih (fun i => base i.castSucc) (fun i => diff i.castSucc)
    let j := Fin.last p
    obtain ⟨r,u,a,hr,⟨la,ha⟩,hbase⟩ :=
      constant_wire (q:=q) v L (base j).val (lt_of_lt_of_le (ZMod.val_lt _) hL)
    obtain ⟨z,f,d,hz,⟨ld,hd⟩,hdiff⟩ :=
      constant_wire (q:=q) u L (diff j).val (lt_of_lt_of_le (ZMod.val_lt _) hL)
    let m := f.snoc (.mul (ld (la (lift b))) d)
    let v' := m.snoc (.add (ld a).castSucc (Fin.last z))
    let o' (i : Fin p) := (ld (la (o i))).castSucc.castSucc
    refine ⟨z+2,v',Fin.snoc o' (Fin.last (z+1)),?_,⟨fun i => (ld (la (lift i))).castSucc.castSucc,?_⟩,?_⟩
    · rw [Nat.succ_mul]; omega
    · intros; simp [v', m, evalWires, hd, ha, hl]
    · intro x k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [v',m,evalWires,hd,ha,hl, hbase, hdiff, j]
      · simp [o',v',m,evalWires,hd,ha,hl,ho]

end OpenProblems.HighSparkGapSVP_V2.Geometry

open OpenProblems.HighSparkGapSVP_V2.Geometry

theorem solution
    (n c : ℕ) (hn : 4 ≤ n) (hc : n ≤ c) :
    ∃ (q : ℕ) (Y D : Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q)),
      q.Prime ∧ q ≤ 2 ^ (8*(n+c+1)) ∧ 2*(n*4) < q ∧
      hasSparkGt Y n ∧ hasSparkGt D n ∧
      isGapSVPYes Y (n*4) ∧ isGapSVPNo D (2*(n*4)) ∧
      ∀ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
        s ≤ 32 * (n+c+1)^4 →
        (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) →
        (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) →
        ∃ (S : ℕ) (red : ThreeCNF n c → Matrix (Fin (n*4)) (Fin (n+n)) (ZMod q)),
          isPolyBitHighSparkSpec n c q (n*4) (n+n) (n*4) (2*(n*4)) n S red := by
  classical
  obtain ⟨q,Y,D,hq,hsize,hT,hSY,hSD,hY,hD⟩ := endpoints n c hn hc
  refine ⟨q,Y,D,hq,hsize,hT,hSY,hSD,hY,hD,?_⟩
  intro s w b hs hy hn'
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let e := finProdFinEquiv (m:=n*4) (n:=n+n)
  let base (t : Fin ((n*4)*(n+n))) := D (e.symm t).1 (e.symm t).2
  let diff (t : Fin ((n*4)*(n+n))) := Y (e.symm t).1 (e.symm t).2 - base t
  obtain ⟨S,v,o,hS,_,ho⟩ := output_wires w b (8*(n+c+1)) hsize _ base diff
  let red (φ : ThreeCNF n c) := if isSatCNF φ then Y else D
  have hred : isSmallConstCircuitReduction S red := by
    refine ⟨⟨v,o⟩,?_⟩
    intro φ i j
    have hidx : flatIdx i j = e (i,j) := by
      apply Fin.ext
      change i.val*(n+n)+j.val = _
      simp [e,finProdFinEquiv, Nat.add_comm,Nat.mul_comm]
    by_cases h : isSatCNF φ
    · simp [red,h,evalSmallConstCircuit,hidx,ho,base,diff,hy φ h]
    · simp [red,h,evalSmallConstCircuit,hidx,ho,base,diff,hn' φ h]
  have htotal : S ≤ 64*(n+c+1)^4 := by
    let a := n+c+1
    have ha : 9 ≤ a := by dsimp [a]; omega
    have hna : 2*n ≤ a := by dsimp [a]; omega
    have hprod : (n*4)*(n+n) ≤ 2*a^2 := by
      nlinarith [Nat.mul_le_mul hna hna]
    have hcost : (n*4)*(n+n)*(6*(8*a)+4) ≤ 32*a^4 := by
      have h1 := Nat.mul_le_mul_right (6*(8*a)+4) hprod
      have h2 : 48*a+4 ≤ 16*a^2 := by nlinarith [Nat.mul_le_mul_left a ha]
      nlinarith [Nat.mul_le_mul_left (2*a^2) h2]
    dsimp [a] at hcost
    omega
  refine ⟨S,red,hq,hsize,by omega,by omega,?_,htotal,by omega,le_rfl,hT,by omega,
    by omega,hred,?_⟩
  · have hsq : n+c+1 ≤ (n+c+1)^2 := by
      simpa using Nat.pow_le_pow_right (show 0 < n+c+1 by omega) (show 1 ≤ 2 by decide)
    omega
  · intro φ
    by_cases h : isSatCNF φ
    · simp [red,h,hSY,hY]
    · simp [red,h,hSD,hD]
