import Definitions.Def_Foundations_Impl_Yao_Secure

/-!
# Yao's garbled circuits: obliviousness in bits with polynomial reductions

`Def_Foundations_Impl_Yao_Secure.oblivious_of_reduction` assumes reductions of cost linear in the
adversary's. Machine reductions built by inlining (`Def_Foundations_InlineForward`, …) are only
polynomial: `cost B ≤ c · (cost A)^e`. As usual (`IndistBits` is trivial for `cost A ≥ 2^λ`, since
an advantage is at most `1`), this gives `λ` bits as soon as

  `2^{λ·e} · 4 W² · c ≤ 2^k`   (`1 ≤ e`),

i.e. a loss of `λ (e − 1) + 2 + 2 log₂ W + log₂ c` bits (`oblivious_of_reduction_poly`).
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

theorem outputsOne_mem {σ : Type} (r : PMF (List Bool × σ)) :
    0 ≤ outputsOne r ∧ outputsOne r ≤ 1 := by
  rw [outputsOne_eq_map]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h : (r.map Prod.fst).toOuterMeasure {y | y = [true]} ≤ 1 := by
    rw [show {y : List Bool | y = [true]} = {[true]} from rfl, PMF.toOuterMeasure_apply_singleton]
    exact PMF.coe_le_one _ _
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

section Poly

variable {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig}
  {g : Impl PRF.sig}

/-- **Obliviousness of Yao's garbling scheme given polynomial reductions** (law level): if the PRF
(computing `F`, well formed) has `k` bits, every adversary `A` has reductions `B_{j,b}`
(`j < W`, `b ∈ {0,1}`) with the law `ReductionLaw` and `cost B ≤ c · (cost A)^e`, `s ≤ 2^ι`,
`1 ≤ e` and `2^{λe} · 4 W² · c ≤ 2^k`, then every implementation with the laws `Laws` is
oblivious with `λ` bits. -/
theorem oblivious_of_reduction_poly (hl : Laws p ι κ F impl)
    (hc : PRFComputes (prfParams k κ ι) g F) (hw : PRF.WellFormed (prfParams k κ ι) g)
    (hs : p.gates ≤ 2 ^ ι) (hsec : PRF.Secure (prfParams k κ ι) g) (c e : ℕ) (he : 1 ≤ e)
    (hred : ∀ A : Machine 1, ∀ (j : Fin (nW p)) (b : Bool), ∃ B : Machine 1,
      ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ c * A.cost ^ e)
    (hpar : (2 : ℝ) ^ (p.secBits * e) * (4 * (nW p : ℝ) ^ 2 * c) ≤ 2 ^ k) :
    Oblivious p impl := by
  intro A
  unfold IndistBits
  obtain ⟨h0a, h0b⟩ := outputsOne_mem (oblExp p impl false A)
  obtain ⟨h1a, h1b⟩ := outputsOne_mem (oblExp p impl true A)
  by_cases hbig : 2 ^ p.secBits ≤ A.cost
  · have hsq : (outputsOne (oblExp p impl false A) - outputsOne (oblExp p impl true A)) ^ 2 ≤ 1 := by
      nlinarith
    have hc' : (2 : ℝ) ^ p.secBits ≤ A.cost := by exact_mod_cast hbig
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) p.secBits]
  push_neg at hbig
  choose Bf hBf hBc using hred A
  have hF := fLen_of hc hw
  rw [adv_eq hl hc hF hs A Bf hBf]
  set a : Bool → Fin (nW p) → ℝ := fun b j =>
    outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) (Bf j b)) -
      outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) (Bf j b)) with ha
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hcost : (0 : ℝ) ≤ A.cost := by positivity
  -- the polynomial cost of the reduction, for `cost A < 2^λ`
  have hpow : ((A.cost ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (p.secBits * (e - 1)) * A.cost := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_mul]
    push_cast
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ hcost
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbig.le) f
  set X : ℝ := (c : ℝ) * ((2 : ℝ) ^ (p.secBits * (e - 1)) * A.cost) with hX
  have hone : ∀ b j, (2 : ℝ) ^ k * (a b j) ^ 2 ≤ X := by
    intro b j
    have h1 := hsec (Bf j b)
    unfold IndistBits at h1
    have h2 : ((Bf j b).cost : ℝ) ≤ c * ((A.cost ^ e : ℕ) : ℝ) := by exact_mod_cast hBc j b
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  have hsum : ∀ b, (2 : ℝ) ^ k * (∑ j, a b j) ^ 2 ≤ (nW p : ℝ) ^ 2 * X := by
    intro b
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a b)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hs2 : (2 : ℝ) ^ k * ∑ j, (a b j) ^ 2 ≤ (nW p : ℝ) * X := by
      rw [Finset.mul_sum]
      calc ∑ j, (2 : ℝ) ^ k * (a b j) ^ 2 ≤ ∑ _j : Fin (nW p), X :=
            Finset.sum_le_sum fun j _ => hone b j
        _ = (nW p : ℝ) * X := by simp
    calc (2 : ℝ) ^ k * (∑ j, a b j) ^ 2 ≤ (2 : ℝ) ^ k * ((nW p : ℝ) * ∑ j, (a b j) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hK.le
      _ = (nW p : ℝ) * ((2 : ℝ) ^ k * ∑ j, (a b j) ^ 2) := by ring
      _ ≤ (nW p : ℝ) * ((nW p : ℝ) * X) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = (nW p : ℝ) ^ 2 * X := by ring
  have h0 := hsum false
  have h1 := hsum true
  set S0 := ∑ j, a false j
  set S1 := ∑ j, a true j
  have hadv : (2 : ℝ) ^ k * (S0 - S1) ^ 2 ≤ 4 * (nW p : ℝ) ^ 2 * X := by
    nlinarith [sq_nonneg (S0 + S1)]
  have hexp : (2 : ℝ) ^ p.secBits * (2 : ℝ) ^ (p.secBits * (e - 1)) = 2 ^ (p.secBits * e) := by
    rw [← pow_add]; congr 1
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hfin : (2 : ℝ) ^ p.secBits * (S0 - S1) ^ 2 * 2 ^ k ≤ A.cost * 2 ^ k := by
    calc (2 : ℝ) ^ p.secBits * (S0 - S1) ^ 2 * 2 ^ k =
          (2 : ℝ) ^ p.secBits * ((2 : ℝ) ^ k * (S0 - S1) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ p.secBits * (4 * (nW p : ℝ) ^ 2 * X) :=
          mul_le_mul_of_nonneg_left hadv (by positivity)
      _ = ((2 : ℝ) ^ p.secBits * (2 : ℝ) ^ (p.secBits * (e - 1))) * (4 * (nW p : ℝ) ^ 2 * c) *
            A.cost := by rw [hX]; ring
      _ = ((2 : ℝ) ^ (p.secBits * e) * (4 * (nW p : ℝ) ^ 2 * c)) * A.cost := by rw [hexp]
      _ ≤ 2 ^ k * A.cost := mul_le_mul_of_nonneg_right hpar hcost
      _ = A.cost * 2 ^ k := by ring
  exact le_of_mul_le_mul_right hfin hK

end Poly

end Foundations.Yao
