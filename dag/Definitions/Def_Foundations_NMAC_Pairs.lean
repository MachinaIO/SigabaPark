import Definitions.Def_Foundations_NMAC_Hop

/-!
# NMAC (Theorem 6.7): collisions of the cascade from its prefix-free security

Boneh–Shoup (v0.6), Section 7.3.1 (p. 265–266): an extendable prefix-free secure PRF is a
computational UHF. Here, for the run of `A` against fresh answers (Game 2, which does not read
`k₁`), the probability that two recorded inputs collide under `K_{k₁}` is bounded through the
**prefix-free adversary `B₂`** of the cascade on `X^{≤ℓ+1}` (`Red2Law`):

`B₂` runs `A` against fresh answers itself, draws `i, j < 2^t` with fair coins, and if
`i < j < Q` (the number of recorded inputs `x_0, …, x_{Q−1}`) queries `x_i ‖ a` and `x_j ‖ a` for a
block `a` with which the two queries are prefix-free (`extB`), and outputs `1` iff the answers are
equal; otherwise it outputs `0`.

* `b2_ideal_le`: in Experiment 1, `B₂` outputs `1` with probability at most `2^{−κ}`;
* `bad_le` (**extendability**, Definition 6.4): with `A.time ≤ 2^t`,
  `E_{k₁}[Pr[collision of K_{k₁}]] ≤ 2^t · 2^t · Pr[B₂ → 1 in Experiment 0]`, because
  `F*(k₁, x) = F*(k₁, y)` implies `F*(k₁, x ‖ a) = F*(k₁, y ‖ a)` (`cascade_extendable`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.NMAC

open SigabaNeo Cslib Foundations.Cascade
open scoped ENNReal

section Pairs

variable (secBits kappa n ell secBits' : ℕ) (fpad : List Bool)
  (F : List Bool → List Bool → List Bool)

/-- The parameters of the cascade on `X^{≤ℓ+1}` attacked by `B₂`. -/
abbrev p2 : PrefixFreePRF.Params := cascadeParams (pFn secBits kappa n) (ell + 1) secBits'

/-- The run of `A` against fresh answers (Game 2), with its final table. -/
noncomputable def mu2 (A : Machine 1) : PMF (List Bool × VTab) :=
  A.runWith (VarPRF.vlOracle (pN secBits kappa n ell secBits') (fun _ => uniformWord kappa))
    (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')) []

/-- The appended block: it differs from the block of the longer input at the position where the
shorter one ends (so that `x ‖ a` and `y ‖ a` are prefix-free for `x ≠ y`). -/
def extB (x y : List (List Bool)) : List Bool :=
  if h : x.length < y.length then (y[x.length]).map not
  else if h' : y.length < x.length then (x[y.length]).map not
  else List.replicate n false

/-- `B₂`'s output on the table `st` and the indices `i, j`, with the fresh-answer law `g`. -/
noncomputable def pairOut (g : List (List Bool) → PMF (List Bool)) (st : VTab) (i j : ℕ) :
    PMF (List Bool) :=
  if h : i < j ∧ j < st.length then
    (g (st[i].1 ++ [extB n st[i].1 st[j].1])).bind fun u =>
      (g (st[j].1 ++ [extB n st[i].1 st[j].1])).map fun v => [decide (u = v)]
  else PMF.pure [false]

/-- **The law of `B₂`** against the fresh-answer law `g`. -/
noncomputable def colLaw (t : ℕ) (A : Machine 1) (g : List (List Bool) → PMF (List Bool)) :
    PMF (List Bool) :=
  (mu2 secBits kappa n ell secBits' A).bind fun x =>
    (NumberKit.expSampler (2 ^ t) t).bind fun i =>
      (NumberKit.expSampler (2 ^ t) t).bind fun j => pairOut n g x.2 i j

/-- **The reduction law of `B₂`**: against the prefix-free challenger with any fresh-answer law
`g`, `B₂` has the law `colLaw`. -/
def Red2Law (t : ℕ) (A B : Machine 1) : Prop :=
  ∀ g : List (List Bool) → PMF (List Bool),
    (B.runWith (PrefixFreePRF.pfOracle (p2 secBits kappa n ell secBits') g)
      (PrefixFreePRF.paramsWord (p2 secBits kappa n ell secBits')) []).map Prod.fst =
      colLaw secBits kappa n ell secBits' t A g

/-- The law of the cascade's answers with a uniform key. -/
noncomputable def casLaw : PMF (List (List Bool) → PMF (List Bool)) :=
  (uniformWord kappa).map fun k xs => PMF.pure (cascade F k xs)

theorem b2_real (t : ℕ) (A B : Machine 1) (hB : Red2Law secBits kappa n ell secBits' t A B) :
    (PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits') (casLaw kappa F) B).map Prod.fst =
      (uniformWord kappa).bind fun k1 =>
        colLaw secBits kappa n ell secBits' t A (fun xs => PMF.pure (cascade F k1 xs)) := by
  unfold PrefixFreePRF.pfExp casLaw
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) ?_
  funext k1
  exact hB _

theorem bind_apply_le_const {α β : Type} (μ : PMF α) (f : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ a, f a b ≤ c) : (μ.bind f) b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, μ a * f a b ≤ ∑' a, μ a * c :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le'
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem map_eq_apply (U : PMF (List Bool)) (u : List Bool) :
    (U.map fun v => [decide (u = v)]) [true] = U u := by
  rw [PMF.map_apply]
  rw [tsum_eq_single u]
  · simp
  · intro v hv
    have : ¬ ([true] = [decide (u = v)]) := by
      simp only [List.cons.injEq, and_true]
      intro h
      exact hv (of_decide_eq_true h.symm).symm
    simp [this]

/-- **`B₂` in Experiment 1** outputs `1` with probability at most `2^{−κ}`. -/
theorem b2_ideal_le (t : ℕ) (A B : Machine 1) (hB : Red2Law secBits kappa n ell secBits' t A B) :
    ((PrefixFreePRF.pfExp (p2 secBits kappa n ell secBits')
      (PrefixFreePRF.idealFun (p2 secBits kappa n ell secBits')) B).map Prod.fst) [true] ≤
      1 / 2 ^ kappa := by
  unfold PrefixFreePRF.pfExp PrefixFreePRF.idealFun
  rw [PMF.pure_bind, hB]
  unfold colLaw
  refine bind_apply_le_const _ _ _ _ fun x => ?_
  refine bind_apply_le_const _ _ _ _ fun i => ?_
  refine bind_apply_le_const _ _ _ _ fun j => ?_
  unfold pairOut
  split_ifs with h
  · refine bind_apply_le_const _ _ _ _ fun u => ?_
    rw [map_eq_apply]
    exact BitString.uniformList_apply_le _ _
  · simp

/-! ### The final table of Game 2 -/

/-- Every recorded input lies in `X^{≤ℓ}`. -/
theorem mu2_inputs (A : Machine 1) :
    ∀ x ∈ (mu2 secBits kappa n ell secBits' A).support,
      ∀ e ∈ x.2, PrefixFreePRF.IsInput (pN secBits kappa n ell secBits') e.1 := by
  intro x hx
  refine PRFMAC.runWith_support_inv _
    (fun st : VTab => ∀ e ∈ st, PrefixFreePRF.IsInput (pN secBits kappa n ell secBits') e.1)
    ?_ _ [] (by simp) x hx
  intro q st hst y hy
  unfold VarPRF.vlOracle at hy
  split at hy
  · rename_i xs _
    split_ifs at hy with hxs
    · split at hy
      · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst
      · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact hst e h
        · rw [List.mem_singleton.mp h]; exact hxs
    · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst
  · rw [PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst

/-- The table never has more entries than `A`'s clock. -/
theorem mu2_len (A : Machine 1) :
    ∀ x ∈ (mu2 secBits kappa n ell secBits' A).support, x.2.length ≤ A.time := by
  intro x hx
  unfold mu2 at hx
  rw [Machine.runWith, ← ProbOracleComp.run_interpret_withTranscript _ _ [] []] at hx
  obtain ⟨⟨r, S, tr⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hinv := ProbOracleComp.runWith_invariant
    (OracleComp.withTranscript (VarPRF.vlOracle (pN secBits kappa n ell secBits')
      (fun _ => uniformWord kappa)))
    (fun st => st.1.length ≤ st.2.length) (by
      rintro q ⟨S₀, tr₀⟩ hS₀ a ⟨S₁, tr₁⟩ hmem
      simp only [OracleComp.withTranscript] at hmem
      obtain ⟨⟨a', S'⟩, hS', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      simp only [List.length_cons]
      simp only at hS₀
      unfold VarPRF.vlOracle at hS'
      split at hS'
      · split_ifs at hS'
        · split at hS'
          · rw [PMF.mem_support_pure_iff] at hS'; simp only [Prod.mk.injEq] at hS'
            rw [hS'.2]; omega
          · obtain ⟨z, -, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hS'
            simp only [Prod.mk.injEq] at hz
            rw [← hz.2, List.length_append]; simp; omega
        · rw [PMF.mem_support_pure_iff] at hS'; simp only [Prod.mk.injEq] at hS'
          rw [hS'.2]; omega
      · rw [PMF.mem_support_pure_iff] at hS'; simp only [Prod.mk.injEq] at hS'
        rw [hS'.2]; omega)
    (A.machine.runOracle A.time (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits')))
    ([], []) (by simp) r (S, tr) hy
  have hq := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time
    (PrefixFreePRF.paramsWord (pN secBits kappa n ell secBits'))).1
  have htr := hq.length_transcript_le _ hy
  simp only at hinv ⊢
  omega

/-! ### Collisions are caught by `B₂` -/

/-- A collision of `K_{k₁}` on two inputs of `X^{≤ℓ}` is a collision of the cascade. -/
theorem cascade_eq_of_hash (hF : ∀ t a, t.length = kappa → a.length = n → (F t a).length = kappa)
    (hpad : kappa + fpad.length = n) (k1 : List Bool) (hk1 : k1.length = kappa)
    (x y : List (List Bool)) (hx : PrefixFreePRF.IsInput (pN secBits kappa n ell secBits') x)
    (hy : PrefixFreePRF.IsInput (pN secBits kappa n ell secBits') y)
    (h : hashK n fpad F k1 x = hashK n fpad F k1 y) : cascade F k1 x = cascade F k1 y := by
  have lx := length_cascade F kappa n hF x k1 hk1 hx.2
  have ly := length_cascade F kappa n hF y k1 hk1 hy.2
  unfold hashK hashH at h
  have := PRFMAC.wordFun_inj (by simp [lx]; omega) (by simp [ly]; omega) h
  exact List.append_cancel_right this

/-- **Pointwise**: a collision in the table is counted by some pair `(i, j)`. -/
theorem coll_le_pairs (t : ℕ) (hF : ∀ t a, t.length = kappa → a.length = n → (F t a).length = kappa)
    (hpad : kappa + fpad.length = n) (k1 : List Bool) (hk1 : k1.length = kappa) (st : VTab)
    (hst : ∀ e ∈ st, PrefixFreePRF.IsInput (pN secBits kappa n ell secBits') e.1)
    (hlen : st.length ≤ 2 ^ t) :
    PRFMAC.ind (Coll (hashK n fpad F k1) st) ≤
      ∑ i ∈ Finset.range (2 ^ t), ∑ j ∈ Finset.range (2 ^ t),
        pairOut n (fun xs => PMF.pure (cascade F k1 xs)) st i j [true] := by
  by_cases hc : Coll (hashK n fpad F k1) st
  · rw [PRFMAC.ind_pos hc]
    unfold Coll at hc
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hc
    push_neg at hc
    obtain ⟨i, j, hi, hj, hij, heq⟩ := hc
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at heq
    have hce := cascade_eq_of_hash secBits kappa n ell secBits' fpad F hF hpad k1 hk1 _ _
      (hst _ (List.getElem_mem _)) (hst _ (List.getElem_mem _)) heq
    have hterm : pairOut n (fun xs => PMF.pure (cascade F k1 xs)) st i j [true] = 1 := by
      unfold pairOut
      rw [dif_pos ⟨hij, hj⟩]
      simp [cascade_extendable F k1 _ _ _ hce]
    calc (1 : ℝ≥0∞) = pairOut n (fun xs => PMF.pure (cascade F k1 xs)) st i j [true] := hterm.symm
      _ ≤ ∑ j' ∈ Finset.range (2 ^ t),
            pairOut n (fun xs => PMF.pure (cascade F k1 xs)) st i j' [true] :=
          Finset.single_le_sum (f := fun j' => pairOut n (fun xs => PMF.pure (cascade F k1 xs))
            st i j' [true]) (fun _ _ => zero_le') (Finset.mem_range.mpr (by omega))
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (2 ^ t),
            pairOut n (fun xs => PMF.pure (cascade F k1 xs)) st i' j' [true])
            (fun _ _ => zero_le') (Finset.mem_range.mpr (by omega))
  · rw [PRFMAC.ind_neg hc]; exact zero_le'

open Classical in
/-- **The collision bound**: `E_{k₁}[Pr[collision]] ≤ 2^t · 2^t · Pr[B₂ → 1 in Experiment 0]`. -/
theorem bad_le (t : ℕ) (hF : ∀ t a, t.length = kappa → a.length = n → (F t a).length = kappa)
    (hpad : kappa + fpad.length = n) (A : Machine 1) (hT : A.time ≤ 2 ^ t) :
    ∑' k1, uniformWord kappa k1 *
        (mu2 secBits kappa n ell secBits' A).toOuterMeasure
          {x | Coll (hashK n fpad F k1) x.2} ≤
      2 ^ t * 2 ^ t * ((uniformWord kappa).bind fun k1 =>
        colLaw secBits kappa n ell secBits' t A (fun xs => PMF.pure (cascade F k1 xs))) [true] := by
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k1 => ?_
  by_cases hk : k1 ∈ (uniformWord kappa).support
  swap
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hk]; simp
  have hk1 := BitString.length_of_mem_support_uniformList hk
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le'
  unfold colLaw
  rw [PMF.toOuterMeasure_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ (mu2 secBits kappa n ell secBits' A).support
  swap
  · have h0 := (PMF.apply_eq_zero_iff _ _).mpr hx
    simp [Set.indicator_apply, h0]
  rw [Set.indicator_apply]
  split_ifs with hc
  · rw [mul_left_comm]
    conv_lhs => rw [← mul_one ((mu2 secBits kappa n ell secBits' A) x)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le'
    rw [GGM.bind2_apply]
    have hp := coll_le_pairs secBits kappa n ell secBits' fpad F t hF hpad k1 hk1 x.2
      (mu2_inputs secBits kappa n ell secBits' A x hx)
      ((mu2_len secBits kappa n ell secBits' A x hx).trans hT)
    rw [PRFMAC.ind_pos (show Coll (hashK n fpad F k1) x.2 from hc)] at hp
    refine hp.trans (le_of_eq ?_)
    have h2 : ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ * 2 ^ t = 1 := by
      rw [show ((2 : ℝ≥0∞) ^ t) = ((2 ^ t : ℕ) : ℝ≥0∞) by push_cast; rfl]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, show (2 : ℝ≥0∞) ^ t * 2 ^ t * ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹ =
      2 ^ t by rw [mul_assoc, mul_comm _ ((2 ^ t : ℕ) : ℝ≥0∞)⁻¹, h2, mul_one], Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (2 ^ t : ℝ≥0∞), h2, one_mul]
  · exact zero_le'

end Pairs

end Foundations.NMAC
