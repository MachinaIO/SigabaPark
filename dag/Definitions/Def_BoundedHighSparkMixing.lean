import Definitions.Def_HighSparkGraphCompiler

namespace FiniteSparkCounting

/-- On a product alphabet, one nonzero coefficient determines the omitted coordinate. -/
theorem hyperplane_card {K A : Type*} [Field K] [Fintype A] {d : ℕ}
    (embed : A → K) (he : Function.Injective embed) (v : Fin (d+1) → K)
    (i : Fin (d+1)) (hi : v i ≠ 0) (b : K)
    [DecidablePred fun f : Fin (d+1) → A => ∑ j, v j * embed (f j) = b] :
    (Finset.univ.filter (fun f : Fin (d+1) → A => ∑ j, v j * embed (f j) = b)).card
      ≤ Fintype.card A ^ d := by
  classical
  let T := (Finset.univ.filter (fun f : Fin (d+1) → A => ∑ j, v j * embed (f j) = b))
  let restrict (x : T) (j : Fin d) := x.val (i.succAbove j)
  have inj : Function.Injective restrict := by
    intro x y h
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    change (∑ j, v j * embed (x.val j)) = b at hx
    change (∑ j, v j * embed (y.val j)) = b at hy
    have off (j : Fin d) : x.val (i.succAbove j) = y.val (i.succAbove j) := congrFun h j
    rw [Fin.sum_univ_succAbove _ i] at hx hy
    simp only [off] at hx
    have onlyi : x.val i = y.val i := he (mul_left_cancel₀ hi (add_right_cancel (hx.trans hy.symm)))
    apply Subtype.ext
    funext z
    by_cases hz : z = i
    · simpa [hz] using onlyi
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hz
      simpa [hj] using off j
  have hcard := Fintype.card_le_of_injective restrict inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard
end FiniteSparkCounting

namespace OpenProblems.HighSparkCoverageCounting

/-- An advice word is split into anchor rows and row-wise restricted remaining rows. -/
private abbrev AnchoredWords {ρ γ δ : Type*} (s : δ → Finset ρ)
    (ok : ∀ t, ((s t) → γ) → ρ → γ → Prop) :=
  Σ t : δ, Σ a : (s t) → γ, (j : {i // i ∉ s t}) → {v : γ // ok t a j.val v}

private def decode {ρ γ δ : Type*} [DecidableEq ρ] (s : δ → Finset ρ)
    (ok : ∀ t, ((s t) → γ) → ρ → γ → Prop) (w : AnchoredWords s ok) (j : ρ) : γ :=
  if h : j ∈ s w.1 then w.2.1 ⟨j,h⟩ else (w.2.2 ⟨j,h⟩).val

/-- If each bad word admits one of the listed anchor sets, all remaining rows
lying in an anchor-determined set of at most b symbols, then the number of bad
words is bounded by the product of the anchor count, the number of possible
anchor values, and b to the number of remaining rows. -/
theorem anchor_count {ρ γ δ : Type*} [Fintype ρ] [Fintype γ] [Fintype δ]
    [DecidableEq ρ] (s : δ → Finset ρ) (ok : ∀ t, ((s t) → γ) → ρ → γ → Prop)
    [∀ t a j, DecidablePred (ok t a j)] (bad : (ρ → γ) → Prop) [DecidablePred bad]
    (u b : ℕ) (hs : ∀ t, (s t).card = u)
    (hb : ∀ t a j, Fintype.card {v // ok t a j v} ≤ b)
    (hcover : ∀ w, bad w → ∃ t, ∀ j ∉ s t, ok t (fun i => w i.val) j (w j)) :
    Fintype.card {w // bad w} ≤ Fintype.card δ * (Fintype.card γ ^ u) * b^(Fintype.card ρ-u) := by
  classical
  let pick (w : {v // bad v}) := Classical.choose (hcover w.val w.property)
  let pack (w : {v // bad v}) : AnchoredWords s ok :=
    ⟨pick w, fun i => w.val i.val, fun j => ⟨w.val j.val,
      Classical.choose_spec (hcover w.val w.property) j.val j.property⟩⟩
  have unpack (w : {v // bad v}) : decode s ok (pack w) = w.val := by
    funext j
    dsimp [decode, pack]
    split <;> rfl
  have hi : Function.Injective pack := by
    intro x y h
    apply Subtype.ext
    rw [← unpack x, ← unpack y, h]
  apply le_trans (Fintype.card_le_of_injective pack hi)
  change Fintype.card (Σ t : δ, Σ a : (s t) → γ, (j : {i // i ∉ s t}) → {v : γ // ok t a j.val v}) ≤ _
  simp only [Fintype.card_sigma, Fintype.card_pi]
  calc
    _ ≤ ∑ t : δ, ∑ _a : (s t) → γ, ∏ _j : {i // i ∉ s t}, b := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.prod_le_prod
      intro j _
      exact hb _ _ _
    _ = _ := by
      have hc (t : δ) : Fintype.card {i // i ∉ s t} = Fintype.card ρ - u := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hs]
      simp [hs, hc, Nat.mul_assoc]
/-- Choose u rows spanning all observed rows when the total span is proper
and the ambient dimension is u+1. -/
private theorem small_anchors {K V ρ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ρ] [DecidableEq ρ]
    (v : ρ → V) {u : ℕ} (hV : Module.finrank K V = u+1) (hu : u ≤ Fintype.card ρ)
    (hbad : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ s : Finset ρ, s.card = u ∧ ∀ j, v j ∈ Submodule.span K (Set.range fun t : s => v t.val) := by
  classical
  let W := Submodule.span K (Set.range v)
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose g hg using hf
  let I := Finset.univ.image g
  have hIc : I.card ≤ u := by
    have h1 : I.card ≤ Module.finrank K W := by simpa [I] using (Finset.card_image_le
      (s := Finset.univ) (f := g))
    have h2 := Submodule.finrank_lt hbad
    change Module.finrank K W < _ at h2
    omega
  obtain ⟨s, hIs, _, hsc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ I) hIc (by simpa using hu)
  refine ⟨s, hsc, fun j => ?_⟩
  have hsubset : Set.range f ⊆ Set.range (fun t : s => v t.val) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨g i, hIs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩, hg i⟩
  apply Submodule.span_mono hsubset
  rw [hs]
  exact Submodule.subset_span (Set.mem_range_self j)

open Classical

/-- A tall random row family fails to span with at most
choose(h,u) times m^u b^(h-u) bad inputs when every proper subspace
contains at most b of the m possible symbols per row in dimension u+1. -/
theorem deficient_row_count {K V ρ γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ρ] [Fintype γ] [DecidableEq ρ]
    (row : ρ → γ → V) {u b : ℕ} (hV : Module.finrank K V = u+1)
    (hu : u ≤ Fintype.card ρ)
    (hthin : ∀ (P : Submodule K V), P ≠ ⊤ → ∀ j,
      (Finset.univ.filter (fun t : γ => row j t ∈ P)).card ≤ b
    ) :
    (Finset.univ.filter (fun w : ρ → γ => Submodule.span K (Set.range fun j => row j (w j)) ≠ ⊤)).card ≤
      (Fintype.card ρ).choose u * (Fintype.card γ ^ u) * b^(Fintype.card ρ-u) := by
  classical
  let ss := Finset.powersetCard u (Finset.univ : Finset ρ)
  let anchors := fun T : ss => T.val
  let spanAt := fun (T : ss) (a : (anchors T) → γ) =>
    Submodule.span K (Set.range fun i : anchors T => row i.val (a i))
  let ok := fun (T : ss) (a : (anchors T) → γ) (i : ρ) (v : γ) => row i v ∈ spanAt T a
  let bad := fun w : ρ → γ => Submodule.span K (Set.range fun j => row j (w j)) ≠ ⊤
  have hsize (T : ss) : (anchors T).card = u := (Finset.mem_powersetCard.mp T.property).2
  have hb (T : ss) (a : (anchors T) → γ) (j : ρ) :
      Fintype.card {v // ok T a j v} ≤ b := by
    have hproper : spanAt T a ≠ ⊤ := by
      intro he
      have hr := finrank_range_le_card (R := K) (fun i : anchors T => row i.val (a i))
      change Module.finrank K (spanAt T a) ≤ _ at hr
      rw [he, finrank_top, hV, Fintype.card_coe, hsize] at hr
      omega
    simpa [ok, Fintype.card_subtype] using hthin (spanAt T a) hproper j
  have hcover (w : ρ → γ) (hw : bad w) :
      ∃ t, ∀ j ∉ anchors t, ok t (fun i => w i.val) j (w j) := by
    obtain ⟨s, hs, hm⟩ := small_anchors (fun j => row j (w j)) hV hu hw
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩, fun j _ => hm j⟩
  simpa [Fintype.card_subtype, bad, ss] using anchor_count anchors ok bad u b hsize hb hcover

/-- With independent bounded coefficients on each row, a spanning family of
input vectors has at most one alphabet fraction in any prescribed proper
subspace, even after a row-dependent translation. -/
theorem bounded_mix_subspace {K A V : Type*} [Field K] [Fintype A] [AddCommGroup V] [Module K V]
    {d : ℕ} (embed : A → K) (hi : Function.Injective embed) (v : Fin (d+1) → V)
    (hv : Submodule.span K (Set.range v) = ⊤) (offset : V) (P : Submodule K V) (hp : P ≠ ⊤) :
    (Finset.univ.filter (fun z : Fin (d+1) → A => offset + ∑ j, embed (z j) • v j ∈ P)).card ≤
      Fintype.card A ^ d := by
  classical
  obtain ⟨f, hf, hP⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hp.lt_top inferInstance
  have hn : ∃ i, f (v i) ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  obtain ⟨i, hi'⟩ := hn
  apply le_trans (Finset.card_le_card ?_) (FiniteSparkCounting.hyperplane_card embed hi
    (fun j => f (v j)) i hi' (-f offset))
  intro z hz
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hm := Submodule.mem_map_of_mem (f := f) (Finset.mem_filter.mp hz).2
  rw [hP, Submodule.mem_bot] at hm
  rw [map_add, map_sum] at hm
  simpa [map_smul, smul_eq_mul, mul_comm] using (eq_neg_of_add_eq_zero_right hm)

/-- Rank-defect count for row-wise offsets plus independently selected bounded
coefficients of a common spanning family. The bound applies to arbitrary
injectively embedded alphabets. -/
theorem bounded_mix_defect {K A V ρ : Type*} [Field K] [Fintype A] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ρ] [DecidableEq ρ] {d u : ℕ}
    (embed : A → K) (hi : Function.Injective embed) (v : Fin (d+1) → V)
    (hv : Submodule.span K (Set.range v) = ⊤) (offset : ρ → V)
    (hV : Module.finrank K V = u+1) (hu : u ≤ Fintype.card ρ) :
    (Finset.univ.filter (fun z : ρ → Fin (d+1) → A =>
      Submodule.span K (Set.range fun i => offset i + ∑ j, embed (z i j) • v j) ≠ ⊤)).card ≤
      (Fintype.card ρ).choose u * ((Fintype.card A ^ (d+1)) ^ u) *
        (Fintype.card A ^ d)^(Fintype.card ρ-u) := by
  classical
  simpa using (deficient_row_count (fun (i : ρ) (z : Fin (d+1) → A) =>
    offset i + ∑ j, embed (z j) • v j) hV hu (fun P hp i =>
      bounded_mix_subspace embed hi v hv (offset i) P hp))

/-- Giving the omitted rows arbitrary values multiplies a bad restriction count
by at most the number of assignments to those rows. -/
private theorem restrict_count {ρ γ : Type*} [Fintype ρ] [Fintype γ] [DecidableEq ρ]
    (J : Finset ρ) (bad : ({i // i ∉ J} → γ) → Prop) :
    (Finset.univ.filter (fun w : ρ → γ => bad (fun j => w j.val))).card ≤
      (Finset.univ.filter bad).card * (Fintype.card γ)^J.card := by
  classical
  let S := Finset.univ.filter (fun w : ρ → γ => bad (fun j => w j.val))
  let T := Finset.univ.filter bad
  let pack (w : S) : T × (J → γ) :=
    (⟨fun j => w.val j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp w.property).2⟩⟩,
     fun i => w.val i.val)
  have hi : Function.Injective pack := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
    · exact congrFun (congrArg (fun w : T × (J → γ) => w.1.val) h) ⟨i,hi⟩
  simpa [S, T, Fintype.card_subtype] using Fintype.card_le_of_injective pack hi

/-- For a 256-symbol alphabet on a square d by d array, the fraction lost for
one restricted row-rank test is at most 2^(-3d) if the discarded row count
plus the ambient dimension minus one is at most half the rows. The statement
uses integer counts throughout. -/
theorem fixed_test_count {K A V : Type*} [Field K] [Fintype A] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d u : ℕ} (hA : Fintype.card A = 256)
    (J : Finset (Fin (d+1))) (hu : 2*(u+J.card) ≤ d+1)
    (embed : A → K) (hi : Function.Injective embed) (v : Fin (d+1) → V)
    (hv : Submodule.span K (Set.range v) = ⊤) (offset : Fin (d+1) → V)
    (hV : Module.finrank K V = u+1) :
    (Finset.univ.filter (fun z : Fin (d+1) → Fin (d+1) → A =>
      Submodule.span K (Set.range fun i : {j // j ∉ J} =>
        offset i.val + ∑ t, embed (z i.val t) • v t) ≠ ⊤)).card * 2^(3*(d+1)) ≤
      Fintype.card (Fin (d+1) → Fin (d+1) → A) := by
  classical
  let bad := fun z : {j // j ∉ J} → Fin (d+1) → A =>
    Submodule.span K (Set.range fun i => offset i.val + ∑ t, embed (z i t) • v t) ≠ ⊤
  change (Finset.univ.filter (fun z : Fin (d+1) → Fin (d+1) → A => bad (fun j => z j.val))).card *
    2^(3*(d+1)) ≤ _
  have hjc : Fintype.card {j // j ∉ J} = d+1-J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hj : J.card ≤ d+1 := by simpa using J.card_le_univ
  have hb := bounded_mix_defect embed hi v hv (fun i : {j // j ∉ J} => offset i.val) hV
    (by rw [hjc]; omega : u ≤ Fintype.card {j // j ∉ J})
  change (Finset.univ.filter bad).card ≤ _ at hb
  rw [hjc, hA] at hb
  have hpow : 256 = 2^8 := by decide
  have hc := (Nat.choose_le_two_pow (d+1-J.card) u).trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.sub_le (d+1) J.card))
  have hr := restrict_count J bad
  have hr2 : (Finset.univ.filter (fun z : Fin (d+1) → Fin (d+1) → A => bad (fun j => z j.val))).card ≤
      (Finset.univ.filter bad).card * (Fintype.card (Fin (d+1) → A))^J.card := by
    convert hr using 1
    all_goals congr 2
    all_goals try ext
    all_goals simp
  refine le_trans (Nat.mul_le_mul_right (2^(3*(d+1))) hr2) ?_
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hc))))
  simp only [Fintype.card_fun, Fintype.card_fin, hA, hpow, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have u1 : d+1-J.card-u + (J.card + u) = d+1 := by omega
  have u2 : 2*(d+1-J.card-u) ≥ d+1 := by omega
  nlinarith [congrArg (fun x : ℕ => 8*d*x) u1]

private theorem union_avoider {X Θ : Type*} [Fintype X] [Fintype Θ] (bad : Θ → Finset X)
    {Q : ℕ} (hθ : Fintype.card Θ < Q) (hX : 0 < Fintype.card X)
    (hb : ∀ t, (bad t).card * Q ≤ Fintype.card X) :
    ∃ x, ∀ t, x ∉ bad t := by
  classical
  let U := Finset.univ.biUnion bad
  by_contra! he
  have hall : U = Finset.univ := by
    ext x
    simpa [U] using he x
  have h1 : U.card ≤ ∑ t, (bad t).card := Finset.card_biUnion_le
  have h2 : U.card * Q ≤ Fintype.card Θ * Fintype.card X := by
    apply le_trans (Nat.mul_le_mul_right _ h1)
    rw [Finset.sum_mul]
    simpa using (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hb t))
  rw [hall, Finset.card_univ, Nat.mul_comm] at h2
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hθ hX)) h2

private theorem projected_rows_span {K : Type*} [Field K] {d : ℕ}
    (I : Finset (Fin d)) (B : Matrix (Fin d) (Fin d) K) (hB : IsUnit B.det) :
    Submodule.span K (Set.range fun j : Fin d => (fun i : I => B j i.val)) = ⊤ := by
  classical
  apply top_unique
  intro y _
  let y' : Fin d → K := fun i => if hi : i ∈ I then y ⟨i,hi⟩ else 0
  let a := Matrix.vecMul y' B⁻¹
  have h : Matrix.vecMul a B = y' := by
    simp [a, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB]
  have hre : (∑ j : Fin d, a j • (fun i : I => B j i.val)) = y := by
    funext i
    simpa [y', i.property, Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun h i.val
  rw [← hre]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self j)))

/-- One alphabet-valued square matrix simultaneously makes every required
restriction of every translated product span its coordinate space. The
bounded perturbation works for the entire finite family. -/
theorem simultaneous_restricted_mixing {K A Φ : Type*} [Field K] [Fintype A] [Fintype Φ]
    {d : ℕ} (hA : Fintype.card A = 256) (hΦ : Fintype.card Φ < 2^(d+1))
    (embed : A → K) (hi : Function.Injective embed)
    (B offset : Φ → Matrix (Fin (d+1)) (Fin (d+1)) K) (hB : ∀ φ, IsUnit (B φ).det) :
    ∃ z : Fin (d+1) → Fin (d+1) → A, ∀ φ (I J : Finset (Fin (d+1))),
      I.Nonempty → 2*(I.card+J.card) ≤ (d+1)+2 →
      Submodule.span K (Set.range fun i : {j // j ∉ J} => fun k : I =>
        offset φ i.val k.val + ∑ j, embed (z i.val j) * B φ j k.val) = ⊤ := by
  classical
  let D := d+1
  let Θ := Φ × Finset (Fin D) × Finset (Fin D)
  let W := Fin D → Fin D → A
  let fails (t : Θ) (z : W) := t.2.1.Nonempty ∧ 2*(t.2.1.card+t.2.2.card) ≤ D+2 ∧
      Submodule.span K (Set.range fun i : {j // j ∉ t.2.2} => fun k : t.2.1 =>
        offset t.1 i.val k.val + ∑ j, embed (z i.val j) * B t.1 j k.val) ≠ ⊤
  let bad := fun t : Θ => Finset.univ.filter (fails t)
  have hnum : Fintype.card Θ < 2^(3*D) := by
    simp only [Θ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    calc
      _ < 2^D*(2^D*2^D) := Nat.mul_lt_mul_of_pos_right hΦ (by positivity)
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hnw : 0 < Fintype.card W := by simp [W,hA]
  have hb (t : Θ) : (bad t).card * 2^(3*D) ≤ Fintype.card W := by
    rcases t with ⟨φ,I,J⟩
    by_cases hI : I.Nonempty
    · by_cases hIJ : 2*(I.card+J.card) ≤ D+2
      · have hp := Finset.card_pos.mpr hI
        let u := I.card-1
        have hc : I.card = u+1 := by dsimp [u]; omega
        have hv : Module.finrank K (I → K) = u+1 := by rw [Module.finrank_pi, Fintype.card_coe, hc]
        have hres := fixed_test_count hA J (by omega : 2*(u+J.card) ≤ d+1) embed hi
          (fun j : Fin (d+1) => fun k : I => B φ j k.val) (projected_rows_span I _ (hB φ))
          (fun i : Fin (d+1) => fun k : I => offset φ i k.val) hv
        have hev (z : W) (i : {j // j ∉ J}) :
            (fun k : I => offset φ i.val k.val) + (∑ j, embed (z i.val j) • (fun k : I => B φ j k.val)) =
            fun k : I => offset φ i.val k.val + ∑ j, embed (z i.val j) * B φ j k.val := by
          funext k
          simp [Finset.sum_apply]
        have henn (z : W) : (fun i : {j // j ∉ J} => (fun k : I => offset φ i.val k.val) +
            (∑ j, embed (z i.val j) • (fun k : I => B φ j k.val))) =
            fun i : {j // j ∉ J} => fun k : I => offset φ i.val k.val + ∑ j, embed (z i.val j) * B φ j k.val :=
          funext (hev z)
        change (Finset.univ.filter (fun z : W => Submodule.span K (Set.range (fun i : {j // j ∉ J} =>
          (fun k : I => offset φ i.val k.val) + ∑ j, embed (z i.val j) • (fun k : I => B φ j k.val))) ≠ ⊤)).card
          * 2^(3*D) ≤ Fintype.card W at hres
        simp only [henn] at hres
        simpa [bad, fails, hI, hIJ, W, D] using hres
      · simp [bad, fails, hIJ]
    · simp [bad, fails, hI]
  obtain ⟨z,hz⟩ := union_avoider bad hnum hnw hb
  refine ⟨z, fun φ I J hI hIJ => ?_⟩
  by_contra hbad
  exact hz (φ,I,J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, hIJ, hbad⟩)

private theorem restricted_kernel {K : Type*} [Field K] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) K) (I J : Finset (Fin d)) (x : Fin d → K)
    (hx : ∀ i ∉ I, x i = 0) (hy : ∀ j ∉ J, T.mulVec x j = 0)
    (hspan : Submodule.span K (Set.range fun j : {t // t ∉ J} => fun i : I => T j.val i.val) = ⊤) :
    x = 0 := by
  classical
  let x' := fun i : I => x i.val
  let F : (I → K) →ₗ[K] K := dotProductBilin K K x'
  have hk : Submodule.span K (Set.range fun j : {t // t ∉ J} => fun i : I => T j.val i.val) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (∑ i : I, x i.val * T j.val i.val) = 0
    rw [← Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => x i * T j.val i)]
    calc
      _ = ∑ i, x i * T j.val i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hn
        simp [hx i hn]
      _ = 0 := by simpa [Matrix.mulVec, dotProduct, mul_comm] using hy j.val j.property
  rw [hspan] at hk
  funext i
  by_cases hi : i ∈ I
  · let i' : I := ⟨i,hi⟩
    have hx0 := hk (show Pi.single i' (1 : K) ∈ (⊤ : Submodule K (I → K)) from trivial)
    change x' ⬝ᵥ Pi.single i' 1 = 0 at hx0
    simpa [dotProduct_single, x', i'] using hx0
  · exact hx i hi

open OpenProblems.HighSparkGraphCompiler OpenProblems.HighSparkGapSVP_V2

/-- A common integer perturbation in [0,255] makes the graph spark exceed
ceil(d/2) simultaneously for a finite family of invertible source bases.
Here the dimension is written d+1 so the row alphabet is nonempty. -/
theorem exists_bounded_spark_mixer {Φ : Type*} [Fintype Φ] {d q : ℕ}
    [Fact (Nat.Prime q)] (hq : 256 ≤ q) (hΦ : Fintype.card Φ < 2^(d+1))
    (scale : ℕ) (B : Φ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hB : ∀ φ, IsUnit (modTransform q (B φ)).det) :
    ∃ A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
      ∀ φ, hasSparkGt (graphMatrix q (perturbed scale A (B φ))) ((d+2)/2) := by
  classical
  let emb : Fin 256 → ZMod q := fun i => (i.val : ZMod q)
  have hi : Function.Injective emb := by
    intro i j he
    apply Fin.ext
    simpa [emb, ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hq),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hq)] using congrArg ZMod.val he
  let base := fun φ => modTransform q (B φ)
  let off := fun φ => (scale : ZMod q) • base φ
  obtain ⟨z, hz⟩ := simultaneous_restricted_mixing (by simp : Fintype.card (Fin 256) = 256)
    hΦ emb hi base off hB
  let A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i j => ((z i j).val : ℤ)
  refine ⟨A, fun i j => ⟨Int.natCast_nonneg _, by dsimp [A]; exact_mod_cast (z i j).isLt⟩, fun φ => ?_⟩
  apply graph_spark_of_restrictions
  intro I J hsmall x hx hy
  by_cases hn : I.Nonempty
  · apply restricted_kernel _ I J x hx hy
    have hnum : 2*(I.card+J.card) ≤ (d+1)+2 := by omega
    have hgood := hz φ I J hn hnum
    convert hgood using 3
    funext i k
    have te (i j : Fin (d+1)) : perturbed scale A (B φ) i j =
        (scale : ℤ) * B φ i j + ∑ h, A i h * B φ h j := by
      unfold perturbed
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply]
      rfl
    change ((perturbed scale A (B φ) i.val k.val : ℤ) : ZMod q) = _
    rw [te]
    simp [modTransform, Matrix.smul_apply, off, base, emb, A]
  · funext i
    exact hx i (fun h => hn ⟨i,h⟩)

/-- Upper bound on the absolute integral graph-check entries for a bounded
perturbation and bounded source basis. -/
theorem graph_height {m scale b : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j < 256) (hB : ∀ i j, (B i j).natAbs ≤ b) :
    ∀ i j, (checks (perturbed scale A B) i j).natAbs ≤ 1 + (scale + 255*m)*b := by
  intro i j
  have ent (s t : Fin m) : (perturbed scale A B s t).natAbs ≤ (scale+255*m)*b := by
    have he : perturbed scale A B s t = (scale : ℤ) * B s t + ∑ k, A s k * B k t := by
      unfold perturbed
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply]
      rfl
    rw [he, Nat.add_mul]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (hB s t)
    · apply (Int.natAbs_sum_le _ _).trans
      calc
        _ ≤ ∑ _k : Fin m, 255*b := by
          apply Finset.sum_le_sum
          intro k _
          rw [Int.natAbs_mul]
          have h := hA s k
          exact Nat.mul_le_mul (by omega) (hB k t)
        _ = _ := by simp; ring
  refine Fin.addCases (motive := fun i => (checks (perturbed scale A B) i j).natAbs ≤ _) ?_ ?_ i
  · intro t
    simp only [checks, Fin.append_left, Int.natAbs_neg]
    exact (ent j t).trans (by omega)
  · intro t
    simp only [checks, Fin.append_right]
    split <;> simp

/-- A finite family of ordinary integral lattice instances yields a common
high-spark, prime-modulus graph reduction whenever the listed uniform height,
YES coefficient cost and strictly-greater-than-two gap bounds hold. -/
theorem compile_family {Φ : Type*} [Fintype Φ] {d q b R Y L : ℕ}
    [Fact (Nat.Prime q)] (hq : 256 ≤ q) (hΦ : Fintype.card Φ < 2^(d+1))
    (B : Φ → Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hB : ∀ φ, IsUnit (modTransform q (B φ)).det)
    (height : ∀ φ i j, ((B φ) i j).natAbs ≤ b)
    (sat : Φ → Prop) (yes : ∀ φ, sat φ → ∃ z, isNonzeroVec z ∧
       l1Norm z ≤ R ∧ l1Norm ((B φ).mulVec z) ≤ Y)
    (no : ∀ φ, ¬ sat φ → ∀ z, isNonzeroVec z → L ≤ l1Norm ((B φ).mulVec z))
    (hgap : 2*Y < L) :
    let a := 255*(d+1)
    let scale := a + 4*a*Y + 2*R + 1
    let τ := R+(scale+a)*Y
    (1+(scale+a)*b)*(2*τ)<q →
    ∃ A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, (∀ i j, 0 ≤ A i j ∧ A i j < 256) ∧
      ∀ φ, let H := graphMatrix q (perturbed scale A (B φ))
           hasSparkGt H ((d+2)/2) ∧ (sat φ → isGapSVPYes H τ) ∧ (¬sat φ → isGapSVPNo H (2*τ)) := by
  intro a scale τ hm
  obtain ⟨A,hA,hs⟩ := exists_bounded_spark_mixer hq hΦ scale B hB
  have ha (j : Fin (d+1)) : ∑ i, (A i j).natAbs ≤ a := by
    calc
      _ ≤ ∑ _i : Fin (d+1), 255 := by
        apply Finset.sum_le_sum
        intro i _
        have := hA i j
        omega
      _ = _ := by simp [a, Nat.mul_comm]
  refine ⟨A,hA,fun φ => ⟨hs φ, ?_, ?_⟩⟩
  · intro h
    obtain ⟨z,hz,hR,hY⟩ := yes φ h
    exact perturbed_yes A (B φ) ha z hz hR hY (le_refl τ)
  · intro h
    exact perturbed_no A (B φ) ha (graph_height A (B φ) hA (height φ)) hm
      (no φ h) (choose_scale a R Y L hgap)

end OpenProblems.HighSparkCoverageCounting
