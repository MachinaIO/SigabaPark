/-
Portions adapted from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC.
Copyright (c) 2026 Karn Seth. Released under the Apache 2.0 license.
-/
import Definitions.Def_Foundations_CBCSharpSmooth
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import Batteries.Tactic.OpenPrivate

/-! # Adaptive prefix-free CBC with the Boneh–Shoup constant -/
namespace Foundations.CBCSharpAdaptive
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open private reachableTraces cbcDecisionTrace cbcDecisionTrace_eq_iff cbcDecisionTrace_map_fst card_accept_eq_sum_reachableTraces card_reachableTraces_sum sum_filter_abs_sub_le tsum_pmf_abs_sub_le uniformOfFintype_bind_comm from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
variable {n : ℕ}

private theorem trace_lower {ℓ : ℕ} (q : ℕ)
    (T : OracleComp (CBCOracleSpec n ℓ) Bool)
    (hT : CBCAdmissible q T) (p : List (CBCInput n ℓ × BitString n)) (hp : p ∈ reachableTraces T) :
    (1 - (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n)) * (((Finset.univ.filter
        (fun f : CBCInput n ℓ → BitString n => cbcDecisionTrace f T = p)).card : ℝ) /
          Fintype.card (CBCInput n ℓ → BitString n)) ≤ ((Finset.univ.filter
        (fun g : BitString n → BitString n => cbcDecisionTrace (cbcMacFinite g) T = p)).card : ℝ) /
          Fintype.card (BitString n → BitString n) := by
  obtain ⟨o0, -, rfl⟩ := Finset.mem_image.1 hp
  set S := (cbcQueryRun o0 T).2.toFinset with hS
  have self : ∀ e ∈ cbcDecisionTrace o0 T, o0 e.1 = e.2 :=
    (cbcDecisionTrace_eq_iff o0 o0 T).1 rfl
  have memS : ∀ x, x ∈ S ↔ ∃ e ∈ cbcDecisionTrace o0 T, e.1 = x := by
    intro x
    rw [hS, List.mem_toFinset, ← cbcDecisionTrace_map_fst, List.mem_map]
  have hagree : ∀ o, cbcDecisionTrace o T = cbcDecisionTrace o0 T ↔
      ∀ x ∈ S, o x = o0 x := by
    intro o
    rw [cbcDecisionTrace_eq_iff]
    constructor
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := (memS x).1 hx
      rw [h e he, self e he]
    · intro h e he
      rw [h e.1 ((memS _).2 ⟨e, he, rfl⟩), self e he]
  have hpf := (hT o0).1; have hkq : S.card ≤ q := (List.toFinset_card_le _).trans (hT o0).2
  set k := S.card; set N := Fintype.card (CBCInput n ℓ); have hkN : k ≤ N := Finset.card_le_univ S
  have hI : (Finset.univ.filter (fun f : CBCInput n ℓ → BitString n =>
      cbcDecisionTrace f T = cbcDecisionTrace o0 T)).card = (2 ^ n) ^ (N - k) := by
    rw [Finset.filter_congr (fun f _ => hagree f), Fintype.card_filter_forall_mem_eq,
      Finset.card_compl]
    congr 1; simp
  have hF : Fintype.card (CBCInput n ℓ → BitString n) = (2 ^ n) ^ N := by
    rw [Fintype.card_fun]; congr 1; simp
  let e : Fin k ≃ S := S.equivFin.symm
  let inputs : Fin k → CBCInput n ℓ := fun i => (e i).1
  have hinj : Function.Injective inputs := fun i j h => e.injective (Subtype.ext h)
  have hmem : ∀ x, x ∈ List.ofFn inputs → x ∈ (cbcQueryRun o0 T).2 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact List.mem_toFinset.1 (e i).2
  have hpf' : CBCPrefixFree (List.ofFn inputs) := fun x hx y hy hxy =>
    hpf x (hmem x hx) y (hmem y hy) hxy
  have hsm := (cbcSmooth_iff n k ℓ _).1 (CBCSharpSmooth.smooth n k ℓ) inputs hinj hpf'
    (fun i => o0 (inputs i))
  have hR : (Finset.univ.filter (fun g : BitString n → BitString n =>
      cbcDecisionTrace (cbcMacFinite g) T = cbcDecisionTrace o0 T)) =
        Finset.univ.filter (fun g : BitString n → BitString n =>
          ∀ i, cbcMacFinite g (inputs i) = o0 (inputs i)) := by
    apply Finset.filter_congr
    intro g _
    rw [hagree]
    constructor
    · intro h i; exact h _ (e i).2
    · intro h x hx
      have := h (e.symm ⟨x, hx⟩)
      simpa [inputs] using this
  rw [hR]
  refine le_trans ?_ hsm
  rw [hI, hF]
  have hX : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow : (2 : ℝ) ^ (-((n * k : ℕ) : ℤ)) = 1 / ((2 : ℝ) ^ n) ^ k := by
    rw [zpow_neg, zpow_natCast, pow_mul, one_div]
  have hratio : (((2 ^ n) ^ (N - k) : ℕ) : ℝ) / (((2 ^ n) ^ N : ℕ) : ℝ) =
      1 / ((2 : ℝ) ^ n) ^ k := by
    push_cast
    rw [show N = (N - k) + k by omega, pow_add, Nat.add_sub_cancel]
    field_simp
  rw [hratio, hpow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hk2 : (k : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ q := by exact_mod_cast hkq
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have hdiv : (k : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hk2 (by positivity)
  linarith
private theorem tree_gap {ℓ : ℕ} (q : ℕ) (T : OracleComp (CBCOracleSpec n ℓ) Bool)
    (hT : CBCAdmissible q T) :
    |((Finset.univ.filter (fun g : BitString n → BitString n =>
        (cbcQueryRun (cbcMacFinite g) T).1 = true)).card : ℝ) /
        Fintype.card (BitString n → BitString n) -
      ((Finset.univ.filter (fun f : CBCInput n ℓ → BitString n =>
        (cbcQueryRun f T).1 = true)).card : ℝ) /
        Fintype.card (CBCInput n ℓ → BitString n)| ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
  rw [card_accept_eq_sum_reachableTraces (fun g : BitString n → BitString n => cbcMacFinite g) T,
    card_accept_eq_sum_reachableTraces (fun f : CBCInput n ℓ → BitString n => f) T]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  have hG : (0 : ℝ) < Fintype.card (BitString n → BitString n) := by
    exact_mod_cast Fintype.card_pos
  have hF : (0 : ℝ) < Fintype.card (CBCInput n ℓ → BitString n) := by
    exact_mod_cast Fintype.card_pos
  apply sum_filter_abs_sub_le (reachableTraces T) _ _ _ _ (by positivity)
  · intro i _; positivity
  · intro p hp; exact trace_lower q T hT p hp
  · rw [← Finset.sum_div, div_eq_one_iff_eq hG.ne']
    exact_mod_cast card_reachableTraces_sum
      (fun g : BitString n → BitString n => cbcMacFinite g) T
  · rw [← Finset.sum_div, div_eq_one_iff_eq hF.ne']
    exact_mod_cast card_reachableTraces_sum
      (fun f : CBCInput n ℓ → BitString n => f) T
theorem adaptive (n q ℓ : ℕ)
    (D : PMF (OracleComp (CBCOracleSpec n ℓ) Bool))
    (hD : ∀ tree, D tree ≠ 0 → CBCAdmissible q tree) :
    |cbcRealSuccess n ℓ D - cbcIdealSuccess n ℓ D| ≤
      (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by
  have hδ : (0 : ℝ) ≤ (q : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) := by positivity
  unfold cbcRealSuccess cbcIdealSuccess
  rw [uniformOfFintype_bind_comm D (fun g T => (cbcQueryRun (cbcMacFinite g) T).1),
    uniformOfFintype_bind_comm D
      (fun (f : CBCInput n ℓ → BitString n) T => (cbcQueryRun f T).1),
    PMF.bind_apply, PMF.bind_apply]
  apply tsum_pmf_abs_sub_le D _ _ _ hδ (fun T => PMF.coe_le_one _ _)
    (fun T => PMF.coe_le_one _ _)
  intro T hT
  rw [PMF.toReal_uniformOfFintype_map_apply_true, PMF.toReal_uniformOfFintype_map_apply_true,
    Finset.nnratCast_dens, Finset.nnratCast_dens]
  exact tree_gap q T (hD T hT)

end Foundations.CBCSharpAdaptive
