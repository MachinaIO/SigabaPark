import Definitions.Def_LatticeAttack_Research_Wall1_NormalizedCoefficientDual

set_option autoImplicit true

/-! A uniform squared minimum for the integer lift of the seven-coordinate dual code. -/
noncomputable section
namespace SigabaNeo.Wall1.NormalizedCoefficientDual
open Finset
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem ternary_short_classification :
    ∀ v : Fin 7 → Fin 3,
      (∑ i, (((v i).val : ℤ)-1)) = 0 →
      (∑ i, (((v i).val : ℤ)-1)^2) ≤ 3 →
      (∀ i, ((v i).val : ℤ)-1 = 0) ∨
      ∃ i j, i ≠ j ∧ ((v i).val : ℤ)-1 = 1 ∧ ((v j).val : ℤ)-1 = -1 ∧
        ∀ k, k ≠ i → k ≠ j → ((v k).val : ℤ)-1 = 0 := by
  decide +kernel

/-- Integer dual-code lifts, before scaling by 1/q, have squared length at least four. -/
theorem dual_integer_sq_min {r : ℕ}
    (c : Fin 7 → Fin r → ZMod 3329) (hinj : Function.Injective c)
    (hc : ∀ i, ∑ j, c i j = 1) (w : Fin 7 → ℤ) (hw : w ≠ 0)
    (hrel : ∀ j, ∑ i, (w i : ZMod 3329) * c i j = 0) :
    4 ≤ ∑ i, (w i)^2 := by
  by_contra hn
  have he : (∑ i, (w i)^2) ≤ 3 := by omega
  have hb (i : Fin 7) : -1 ≤ w i ∧ w i ≤ 1 := by
    have ht : (w i)^2 ≤ ∑ j, (w j)^2 := single_le_sum (fun j _ ↦ sq_nonneg (w j)) (mem_univ i)
    have hs : (w i)^2 ≤ 3 := ht.trans he
    constructor <;> nlinarith
  have hlo : (-7 : ℤ) ≤ ∑ i, w i := by
    have h := sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ ↦ (hb i).1)
    simpa using h
  have hhi : (∑ i, w i) ≤ (7 : ℤ) := by
    have h := sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ ↦ (hb i).2)
    simpa using h
  have hmod : ((∑ i, w i : ℤ) : ZMod 3329) = 0 := by
    simpa only [Int.cast_sum] using dual_relation_sum_zero c hc (fun i ↦ (w i : ZMod 3329)) hrel
  have hd : (3329 : ℤ) ∣ ∑ i, w i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hsum : (∑ i, w i) = 0 := by
    obtain ⟨k,hk⟩ := hd
    omega
  let v : Fin 7 → Fin 3 := fun i ↦ ⟨(w i+1).toNat, by have := hb i; omega⟩
  have hv (i : Fin 7) : ((v i).val : ℤ)-1 = w i := by
    dsimp [v]
    have := hb i
    omega
  have hs := ternary_short_classification v (by simpa only [hv] using hsum)
    (by simpa only [hv] using he)
  simp only [hv] at hs
  rcases hs with hz | ⟨i,j,hij,hi,hj,hrest⟩
  · exact hw (funext hz)
  · have hpair (k : Fin r) : (1 : ZMod 3329)*c i k + (-1)*c j k = 0 := by
      have h := hrel k
      have heq : (∑ l, (w l : ZMod 3329)*c l k) =
          (w i : ZMod 3329)*c i k + (w j : ZMod 3329)*c j k := by
        calc
          _ = ∑ l ∈ ({i,j} : Finset (Fin 7)), (w l : ZMod 3329)*c l k := by
            symm
            apply sum_subset (subset_univ _)
            intro l _ hl
            have hn : l ≠ i ∧ l ≠ j := by simpa only [mem_insert, mem_singleton, not_or] using hl
            simp [hrest l hn.1 hn.2]
          _ = _ := sum_pair hij
      simpa only [heq, hi, hj, Int.cast_one, Int.cast_neg] using h
    have hz := pair_relation_trivial (c i) (c j) (hc i) (hc j)
      (fun h ↦ hij (hinj h)) 1 (-1) hpair
    exact one_ne_zero hz.1

/-- The uniform lower bound is attained by an admissible rank-four coefficient encoding. -/
theorem dual_minimum_attained :
    ∃ p ∈ SlackMomentCertificate.admissibleEncodings 7 4, ∃ w : Fin 7 → ℤ,
      w ≠ 0 ∧ (∀ j, ∑ i, (w i : ZMod 3329) * p.2 i j = 0) ∧ ∑ i, (w i)^2 = 4 := by
  let a : Fin 4 ↪ Fin 7 := ⟨Fin.castAdd 3, Fin.castAdd_injective 4 3⟩
  let c : Fin 7 → Fin 4 → ZMod 3329 :=
    ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
      ![1,1,-1,0], ![1,1,0,-1], ![1,0,1,-1]]
  refine ⟨(a,c), ?_, ![-1,-1,1,0,1,0,0], ?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    decide +kernel
  · decide +kernel

end SigabaNeo.Wall1.NormalizedCoefficientDual
#print axioms SigabaNeo.Wall1.NormalizedCoefficientDual.dual_integer_sq_min

#print axioms SigabaNeo.Wall1.NormalizedCoefficientDual.dual_minimum_attained
