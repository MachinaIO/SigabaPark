import Definitions.Def_Foundations_SubsetSumDecoder

/-! Boneh–Shoup §3.7.2. Wrong guesses randomize the target whenever their
difference from the true count is a unit. This includes composite moduli
whose prime factors are all greater than the largest possible difference. -/
namespace Foundations.SubsetSumUnits
open Cslib Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.GoldreichLevin SubsetSumProjection SubsetSumDecoder
open scoped BigOperators
variable {n q : ℕ} [NeZero q] {Ω : Type} [Fintype Ω]

def SmallUnits (n q : ℕ) := ∀ d : ℕ, 0<d → d≤2*n+1 → d.Coprime q

theorem difference (hq : SmallUnits n q) {g c : ℕ} (hg : g≤2*n+1) (hc : c≤2*n+1) (h : g≠c) :
    IsUnit ((g : ZMod q)-(c : ZMod q)) := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hu := (ZMod.isUnit_iff_coprime (c-g) q).2 (hq _ (by omega) (by omega))
    rw [Nat.cast_sub hlt.le] at hu
    simpa only [neg_sub] using hu.neg
  · have hu := (ZMod.isUnit_iff_coprime (g-c) q).2 (hq _ (by omega) (by omega))
    simpa only [Nat.cast_sub hgt.le] using hu

theorem wrong_unit (s r : Fin n → Bool) (g : ℕ) (hu : IsUnit ((g : ZMod q)-(count s r : ZMod q))) :
    samples (q := q) s r g = uniformOfFintype (Instance n q) := by
  obtain ⟨u,he⟩ := hu
  let e : Instance n q ≃ Instance n q := {
    toFun := fun v => (v.1,BitString.SubsetSum.hash v.1 s + (u : ZMod q)*v.2)
    invFun := fun v => (v.1,(↑u⁻¹ : ZMod q)*(v.2-BitString.SubsetSum.hash v.1 s))
    left_inv := by rintro ⟨a,z⟩; simp [←mul_assoc]
    right_inv := by rintro ⟨a,z⟩; simp [←mul_assoc] }
  rw [decomposition,← he]
  exact uniformOfFintype_map_equiv e

theorem parity_general (hq : SmallUnits n q) (s r : Fin n → Bool) (D : Instance n q → PMF Bool) :
    (((planted s).bind (fun atg => predict D atg r)) (parity s r)).toReal =
      1/2 + ((((planted s).bind D) true).toReal -
        (((uniformOfFintype (Instance n q)).bind D) true).toReal)/(2*(n+1)) := by
  classical
  let c := count s r
  have hc : c≤n := count_le s r
  let k : Fin (n+1) := ⟨c/2,by omega⟩
  let x := (((planted s).bind D) true).toReal
  let y := (((uniformOfFintype (Instance n q)).bind D) true).toReal
  have val (g : ℕ) (hg : g≤2*n+1) :
      (((samples s r g).bind D) true).toReal = if g=c then x else y := by
    split
    · rename_i he; subst g; rw [correct]
    · rename_i he
      rw [wrong_unit s r g (difference hq hg (by omega : c≤2*n+1) he)]
  rw [distribution,toReal_uniformOfFintype_bind_apply,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have term (j : Fin (n+1)) :
      (((uniformOfFintype Bool).bind fun b =>
        ((samples s r (2*j.val+b.toNat)).bind D).map (decode b)) (parity s r)).toReal =
      1/2 + if j=k then (x-y)/2 else 0 := by
    rw [toReal_uniformOfFintype_bind_apply,Fintype.expect_eq_sum_div_card,Fintype.card_bool,Fintype.sum_bool]
    simp only [decode_mass,Bool.toNat_true,Bool.toNat_false,Nat.add_zero]
    have hj := j.isLt
    rw [val _ (by omega),val _ (by omega)]
    change _ = _
    by_cases he : j=k
    · have eq : j.val=c/2 := congrArg Fin.val he
      rw [if_pos he]
      by_cases hb : c%2=1
      · have H : 2*j.val+1=c := by omega
        have N : 2*j.val≠c := by omega
        rw [if_pos H,if_neg N]
        simp [parity,show count s r=c from rfl,hb]; ring
      · have N : 2*j.val+1≠c := by omega
        have H : 2*j.val=c := by omega
        rw [if_pos H,if_neg N]
        simp [parity,show count s r=c from rfl,hb]; ring
    · have ne : j.val≠c/2 := fun e => he (Fin.ext e)
      have hn : 2*j.val+1≠c := by omega
      have hn' : 2*j.val≠c := by omega
      cases parity s r <;> simp [he,hn,hn'] <;> ring
  simp_rw [term]
  change _ = 1/2 + (x-y)/(2*((n:ℝ)+1))
  simp [Finset.sum_add_distrib]
  field_simp
  <;> ring

theorem accuracy_general (hq : SmallUnits n q) (ρ : PMF Ω) (D : Ω → Instance n q → Bool) :
    (𝔼 a : Weights n q, accuracy ρ D a) = 1/2+gap ρ D/(2*(n+1)) := by
  simp_rw [by_query]
  rw [Finset.expect_comm]
  have key (s r : BitString n) :
      (𝔼 a : Weights n q, ((predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r) (parity s r)).toReal) =
      1/2 + ((((planted s).bind (observe ρ D)) true).toReal -
        (((uniformOfFintype (Instance n q)).bind (observe ρ D)) true).toReal)/(2*(n+1)) := by
    have h := parity_general hq s r (observe ρ D)
    simpa only [planted,PMF.bind_map,Function.comp_def,toReal_uniformOfFintype_bind_apply] using h
  calc
    _ = 𝔼 s : BitString n, 𝔼 r : BitString n, 𝔼 a : Weights n q,
        ((predict (observe ρ D) (a,BitString.SubsetSum.hash a s) r) (parity s r)).toReal := by
      apply Finset.expect_congr rfl; intro s _; rw [Finset.expect_comm]
    _ = _ := by
      simp_rw [key,Fintype.expect_const]
      rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_div,Finset.expect_sub_distrib,Fintype.expect_const]
      rfl

theorem inversion_general (hq : SmallUnits n q) (ρ : PMF Ω) (D : Ω → Instance n q → Bool)
    (δ : ℝ) (hδ : 0<δ) (k : ℕ) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    (|gap ρ D|/(2*(n+1))-δ)/8 ≤ 𝔼 a : Weights n q, success ρ D k a := by
  have local_bound (a : Weights n q) : |accuracy ρ D a-1/2| ≤ δ+8*success ρ D k a := by
    by_cases h : δ≤|accuracy ρ D a-1/2|
    · have hi := invertSigned_success_ge (BitString.SubsetSum.hash a) (pred D a) (fun _ => coins n q ρ)
        _ (hδ.trans_le h) hk (le_refl _) (hsize.trans (by gcongr))
      change |accuracy ρ D a-1/2|/8 ≤ success ρ D k a at hi
      linarith
    · have hpos : 0≤success ρ D k a := ENNReal.toReal_nonneg
      linarith
  have hh := (Finset.abs_expect_le Finset.univ (fun a : Weights n q => accuracy ρ D a-1/2)).trans
    (Finset.expect_le_expect (fun a _ => local_bound a))
  rw [Finset.expect_sub_distrib,Fintype.expect_const,accuracy_general hq,add_sub_cancel_left,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ)≤2*(n+1)),Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect] at hh
  linarith
end Foundations.SubsetSumUnits
