import Definitions.Def_Foundations_Impl_Yao_AuthHyb

/-!
# Yao's garbled circuits are authentic if the PRF is secure (law level)

Authenticity (Boneh–Shoup Section 23.3.5, Attack Game 23.2 / Definition 23.3, p. 1027–1028) of the
standard-model `Garble0` of `Def_Foundations_Impl_Yao` (point-and-permute, `H` instantiated by a
PRF `F : {0,1}^κ × {0,1}^{ι+3} → {0,1}^{κ+1}` with `k` bits, `prfParams k κ ι`). The book leaves
the proof to the reader (p. 1028). The construction and its `Decode` are unchanged.

## The argument

Let `P_i` be the probability that the adversary's output reveals the key of an inactive output
token (`ForgeE`) against the challenger answering from hybrid `i` (`ansH … i`) of the
obliviousness proof (`Def_Foundations_Impl_Yao_AuthGames`, `…_AuthHyb`), `W = n + 1 + s` the
number of wires, `k_out` the number of outputs.

* `Pr[A wins] ≤ P_0` (`authWin_le`): an accepted `Ŷ ≠ Eval(F, X)` contains an inactive token;
* `P_j ≤ Pr[B_j → 1 | real]` (`auth_real_side`);
* `Pr[B_j → 1 | ideal] ≤ P_{j+1} + k_out · 2^{-(κ+1)}` (`auth_ideal_side_enn`): `B_j` checks a
  forgery on the wire `j` itself with its oracle at the unused point `z*`;
* `P_W ≤ k_out · 2^{-κ}` (`last_bound`).

Hence (`authWin_le_sum`)

  `Pr[A wins] ≤ Σ_{j<W} PRFadv[B_j] + (W + 2) · k_out · 2^{-(κ+1)}`.

## Security in bits (`authentic_of_reduction`)

If every `B_j` costs at most `c · (cost A)^e` (`1 ≤ e`), the PRF has `k` bits, `s < 2^ι` and

  `2^{λ(e+1)} · 4 W² · c ≤ 2^k`   and   `2^λ · (W + 2) · k_out ≤ 2^κ`,

then the scheme has `λ` bits of authenticity. **Bit loss.** For `cost A < 2^λ` each
`PRFadv[B_j] ≤ (c 2^{λ(e−1)} cost A / 2^k)^{1/2}`; the sum over `W` steps is turned into
`2^λ Σ PRFadv ≤ cost A / 2` by the first condition: a loss of `λ(e + 1) + 2 + 2 log₂ W + log₂ c`
bits of PRF security (a search game, linear in the probability, against the squared advantage of
the PRF notion, costs `λ` more bits than the obliviousness bound). The second condition, a loss of
`log₂((W + 2) k_out)` bits of key length, pays for guessing tokens.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

theorem prob_le_one' {α : Type} (μ : PMF α) (E : α → Prop) : prob μ E ≤ 1 := by
  unfold prob
  have h : μ.toOuterMeasure {a | E a} ≤ 1 := by
    calc μ.toOuterMeasure {a | E a} ≤ μ.toOuterMeasure Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

theorem toOuterMeasure_ne_top' {α : Type} (μ : PMF α) (s : Set α) : μ.toOuterMeasure s ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact μ.tsum_coe_indicator_ne_top _

theorem toReal_out (n m : ℕ) :
    ((n : ENNReal) * ((2 : ENNReal) ^ m)⁻¹).toReal = (n : ℝ) / 2 ^ m := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp [div_eq_mul_inv]

section Sum

variable {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig}
  {g : Impl PRF.sig}

/-- The probability of `ForgeE` against hybrid `i`. -/
noncomputable def forgeP (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (A : Machine 1) (i : ℕ) : ℝ :=
  prob (runS p A (ansH p ι κ F i)) (ForgeE (ι := ι) (κ := κ) p)

/-- **The hybrid argument for authenticity**: the winning probability is at most the sum of the
PRF advantages of the `W` reductions plus `(W + 2) · k_out · 2^{-(κ+1)}`. -/
theorem authWin_le_sum (hl : Laws p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hF : FLen ι κ F) (hs : p.gates < 2 ^ ι) (A : Machine 1) (Bf : Fin (nW p) → Machine 1)
    (hB : ∀ j, AuthReductionLaw p ι κ F k A (Bf j) j) :
    prob (authExp p impl A) AuthWins ≤
      (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j)))) + ((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1) := by
  have h0 : prob (authExp p impl A) AuthWins ≤ forgeP p ι κ F A 0 :=
    prob_le_prob _ _ _ _ (authWin_le hl hF A)
  have hW : forgeP p ι κ F A (nW p) ≤ (p.outputs : ℝ) / 2 ^ κ := by
    unfold forgeP prob
    rw [← toReal_out]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (by positivity))) (last_bound p ι κ F A)
  have hstep : ∀ j : Fin (nW p), forgeP p ι κ F A j - forgeP p ι κ F A (j + 1) ≤
      (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) (Bf j)) -
        outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) (Bf j))) +
        (p.outputs : ℝ) / 2 ^ (κ + 1) := by
    intro j
    have hr := auth_real_side g hc (hB j)
    have hi : outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) (Bf j)) ≤
        forgeP p ι κ F A (j + 1) + (p.outputs : ℝ) / 2 ^ (κ + 1) := by
      rw [outputsOne_eq_map]
      have := auth_ideal_side_enn hF hs (hB j)
      calc _ ≤ ((runS p A (ansH p ι κ F (j + 1))).toOuterMeasure {r | ForgeE p r} +
            p.outputs * ((2 : ENNReal) ^ (κ + 1))⁻¹).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top' _ _,
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.inv_ne_top.mpr (by positivity))⟩) this
        _ = _ := by
          rw [ENNReal.toReal_add (toOuterMeasure_ne_top' _ _) (ENNReal.mul_ne_top
            (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))), toReal_out]
          rfl
    unfold forgeP at hi ⊢
    linarith
  have htel : forgeP p ι κ F A 0 - forgeP p ι κ F A (nW p) =
      ∑ j : Fin (nW p), (forgeP p ι κ F A j - forgeP p ι κ F A (j + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => forgeP p ι κ F A i - forgeP p ι κ F A (i + 1)),
      Finset.sum_range_sub']
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  rw [← htel, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (nW p : ℝ) * ((p.outputs : ℝ) / 2 ^ (κ + 1)) + (p.outputs : ℝ) / 2 ^ κ =
      ((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1) := by
    rw [pow_succ]; field_simp
  linarith

/-! ### Security in bits -/

/-- **Authenticity of Yao's garbling scheme given the reductions** (law level): if the PRF
(computing `F`, well formed) has `k` bits, every adversary `A` has reductions `B_j` (`j < W`) with
the law `AuthReductionLaw` and `cost B ≤ c · (cost A)^e`, `1 ≤ e`, `s < 2^ι`,
`2^{λ(e+1)} · 4 W² · c ≤ 2^k` and `2^λ · (W + 2) · k_out ≤ 2^κ`, then every implementation with the
laws `Laws` is authentic with `λ` bits. -/
theorem authentic_of_reduction (hl : Laws p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hw : PRF.WellFormed (prfParams k κ ι) g) (hs : p.gates < 2 ^ ι)
    (hsec : PRF.Secure (prfParams k κ ι) g) (c e : ℕ) (he : 1 ≤ e)
    (hred : ∀ A : Machine 1, ∀ j : Fin (nW p), ∃ B : Machine 1,
      AuthReductionLaw p ι κ F k A B j ∧ B.cost ≤ c * A.cost ^ e)
    (hpar : (2 : ℝ) ^ (p.secBits * (e + 1)) * (4 * (nW p : ℝ) ^ 2 * c) ≤ 2 ^ k)
    (hstat : (2 : ℝ) ^ p.secBits * (((nW p : ℝ) + 2) * p.outputs) ≤ 2 ^ κ) :
    Authentic p impl := by
  intro A
  unfold WinBits
  have hcost1 : (1 : ℝ) ≤ A.cost := by exact_mod_cast Machine.one_le_cost A
  have hwin1 := prob_le_one' (authExp p impl A) AuthWins
  have hwin0 : 0 ≤ prob (authExp p impl A) AuthWins := ENNReal.toReal_nonneg
  by_cases hbig : 2 ^ p.secBits ≤ A.cost
  · have hc' : (2 : ℝ) ^ p.secBits ≤ A.cost := by exact_mod_cast hbig
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) p.secBits]
  push Not at hbig
  choose Bf hBf hBc using hred A
  have hF := fLen_of hc hw
  have hsum := authWin_le_sum hl hc hF hs A Bf hBf
  set a : Fin (nW p) → ℝ := fun j =>
    outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) (Bf j)) -
      outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) (Bf j)) with ha
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hcost : (0 : ℝ) ≤ A.cost := by positivity
  have hpow : ((A.cost ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p.secBits * (e - 1)) * A.cost := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_mul]
    push_cast
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ hcost
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbig.le) f
  set X : ℝ := (c : ℝ) * ((2 : ℝ) ^ (p.secBits * (e - 1)) * A.cost) with hX
  have hone : ∀ j, (2 : ℝ) ^ k * (a j) ^ 2 ≤ X := by
    intro j
    have h1 := hsec (Bf j)
    unfold IndistBits at h1
    have h2 : ((Bf j).cost : ℝ) ≤ c * ((A.cost ^ e : ℕ) : ℝ) := by exact_mod_cast hBc j
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  have hS : (2 : ℝ) ^ k * (∑ j, a j) ^ 2 ≤ (nW p : ℝ) ^ 2 * X := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hs2 : (2 : ℝ) ^ k * ∑ j, (a j) ^ 2 ≤ (nW p : ℝ) * X := by
      rw [Finset.mul_sum]
      calc ∑ j, (2 : ℝ) ^ k * (a j) ^ 2 ≤ ∑ _j : Fin (nW p), X :=
            Finset.sum_le_sum fun j _ => hone j
        _ = (nW p : ℝ) * X := by simp
    calc (2 : ℝ) ^ k * (∑ j, a j) ^ 2 ≤ (2 : ℝ) ^ k * ((nW p : ℝ) * ∑ j, (a j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hK.le
      _ = (nW p : ℝ) * ((2 : ℝ) ^ k * ∑ j, (a j) ^ 2) := by ring
      _ ≤ (nW p : ℝ) * ((nW p : ℝ) * X) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = (nW p : ℝ) ^ 2 * X := by ring
  set S := ∑ j, a j
  have hexp : (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ (p.secBits * (e - 1)) =
      2 ^ (p.secBits * (e + 1)) := by
    rw [← pow_add, ← pow_add]; congr 1
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  -- `(2^λ S)² ≤ cost A / 4 ≤ (cost A / 2)²`
  have hsq : ((2 : ℝ) ^ p.secBits * S) ^ 2 * 2 ^ k ≤ (A.cost / 2) ^ 2 * 2 ^ k := by
    calc ((2 : ℝ) ^ p.secBits * S) ^ 2 * 2 ^ k =
          (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ p.secBits * ((2 : ℝ) ^ k * S ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ p.secBits * ((nW p : ℝ) ^ 2 * X) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = ((2 : ℝ) ^ p.secBits * (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ (p.secBits * (e - 1))) *
            (4 * (nW p : ℝ) ^ 2 * c) * (A.cost / 4) := by rw [hX]; ring
      _ = (2 : ℝ) ^ (p.secBits * (e + 1)) * (4 * (nW p : ℝ) ^ 2 * c) * (A.cost / 4) := by
          rw [hexp]
      _ ≤ 2 ^ k * (A.cost / 4) := mul_le_mul_of_nonneg_right hpar (by positivity)
      _ ≤ 2 ^ k * ((A.cost / 2) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          nlinarith
      _ = (A.cost / 2) ^ 2 * 2 ^ k := by ring
  have hsq' : ((2 : ℝ) ^ p.secBits * S) ^ 2 ≤ (A.cost / 2) ^ 2 := le_of_mul_le_mul_right hsq hK
  have hS2 : (2 : ℝ) ^ p.secBits * S ≤ A.cost / 2 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ p.secBits * S - A.cost / 2),
      sq_nonneg ((2 : ℝ) ^ p.secBits * S + A.cost / 2)]
  have hst : (2 : ℝ) ^ p.secBits * (((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1)) ≤ A.cost / 2 := by
    have h2 : (0 : ℝ) < 2 ^ (κ + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h2 (by norm_num : (0 : ℝ) < 2), pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) κ]
  calc (2 : ℝ) ^ p.secBits * prob (authExp p impl A) AuthWins ≤
        (2 : ℝ) ^ p.secBits * (S + ((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ) ^ p.secBits * S +
        (2 : ℝ) ^ p.secBits * (((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1)) := by ring
    _ ≤ A.cost / 2 + A.cost / 2 := add_le_add hS2 hst
    _ = A.cost := by ring

end Sum

end Foundations.Yao
