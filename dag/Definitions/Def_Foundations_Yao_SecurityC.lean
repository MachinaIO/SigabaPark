import Definitions.Def_Foundations_Impl_Yao_Authentic
import Definitions.Def_Foundations_Yao_GarbleCost
namespace Foundations.Yao.LawsC
open SigabaNeo Garbling Cslib
variable {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig} {g : Impl PRF.sig}
theorem oblExp_out (hl : LawsC p ι κ F impl) (A : Machine 1) (b : Bool) :
    outputsOne (oblExp p impl b A) = hybOut p ι κ F A b 0 := by
  unfold oblExp hybOut expA
  rw [LawsC.oblOracle_eq hl, oneShot_ext p _ (fun f x => hyb p ι κ F f (val f x) 0) b b
    (fun f x₀ x₁ hf h₀ h₁ => realAns_eq_hyb0 p ι κ F f (if b then x₁ else x₀)
      (by cases b <;> simpa))]


theorem adv_eq (hl : LawsC p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hF : FLen ι κ F) (hs : p.gates ≤ 2 ^ ι) (A : Machine 1) (Bf : Fin (nW p) → Bool → Machine 1)
    (hB : ∀ j b, ReductionLaw p ι κ F k A (Bf j b) j b) :
    outputsOne (oblExp p impl false A) - outputsOne (oblExp p impl true A) =
      (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j false)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j false)))) -
      ∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j true)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j true))) := by
  have hstep : ∀ b, (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι)
      (PRF.realFun (prfParams k κ ι) g) (Bf j b)) - outputsOne (PRF.prfExp (prfParams k κ ι)
      (PRF.idealFun (prfParams k κ ι)) (Bf j b)))) =
      hybOut p ι κ F A b 0 - hybOut p ι κ F A b (nW p) := by
    intro b
    have : ∀ j : Fin (nW p), outputsOne (PRF.prfExp (prfParams k κ ι)
        (PRF.realFun (prfParams k κ ι) g) (Bf j b)) - outputsOne (PRF.prfExp (prfParams k κ ι)
        (PRF.idealFun (prfParams k κ ι)) (Bf j b)) =
        hybOut p ι κ F A b j - hybOut p ι κ F A b (j + 1) := by
      intro j
      rw [prf_real_side g hc (hB j b), prf_ideal_side hF hs (hB j b)]
      rfl
    simp only [this]
    rw [Fin.sum_univ_eq_sum_range (fun i => hybOut p ι κ F A b i - hybOut p ι κ F A b (i + 1)),
      Finset.sum_range_sub']
  rw [hstep, hstep, LawsC.oblExp_out hl, LawsC.oblExp_out hl, hybOut_last]
  ring


theorem oblivious_of_reduction_poly (hl : LawsC p ι κ F impl)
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
  rw [LawsC.adv_eq hl hc hF hs A Bf hBf]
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

theorem authWin_le_sum (hl : LawsC p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
    (hF : FLen ι κ F) (hs : p.gates < 2 ^ ι) (A : Machine 1) (Bf : Fin (nW p) → Machine 1)
    (hB : ∀ j, AuthReductionLaw p ι κ F k A (Bf j) j) :
    prob (authExp p impl A) AuthWins ≤
      (∑ j : Fin (nW p), (outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g)
          (Bf j)) - outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι))
          (Bf j)))) + ((nW p : ℝ) + 2) * p.outputs / 2 ^ (κ + 1) := by
  have h0 : prob (authExp p impl A) AuthWins ≤ forgeP p ι κ F A 0 :=
    prob_le_prob _ _ _ _ (LawsC.authWin_le hl hF A)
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


theorem authentic_of_reduction (hl : LawsC p ι κ F impl) (hc : PRFComputes (prfParams k κ ι) g F)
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
  have hsum := LawsC.authWin_le_sum hl hc hF hs A Bf hBf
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


end Foundations.Yao.LawsC
