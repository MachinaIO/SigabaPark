import Definitions.Def_Foundations_RSARevealTableClock

/-! # Exact law of a completed RSA blinding table

The bounded sampler aborts the whole reveal simulation on timeout. Every
accepted table has the same point mass. Its success on any adaptive predicate
is exactly the normalized ideal accepted-table success multiplied by the
probability of avoiding timeout. -/
namespace Foundations.RSARevealTableLaw
open Cslib.Probability.PMF RSARevealRange RSARevealResidues RSARevealExperiment
open RSARevealSampling RSARevealTableClock RSATDF
open scoped ENNReal BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

abbrev Accepted (e b : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool) :=
  Blinders e (interval b hb) (y:ZMod n) m

noncomputable def pack (e b : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    (r : I → Option (ZMod n)) : Option (Accepted e b hb y m) := by
  classical
  let z := fun i => (r i).getD 0
  exact if h : (∀ i, (r i).isSome) ∧ ∀ i, exposed e y z m i ∈ interval b hb then some ⟨z,h.2⟩ else none

noncomputable def sampled (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool) :=
  (table e b T hb y m).map (pack e b hb y m)

theorem decode (e b : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    (r : I → Option (ZMod n)) (z : Accepted e b hb y m) :
    pack e b hb y m r = some z ↔ r = fun i => some (z.val i) := by
  constructor
  · intro h; simp only [pack] at h; split at h
    · rename_i hh
      cases h
      funext i
      cases he : r i with
      | none => have := hh.1 i; simp [he] at this
      | some a => simp [he]
    · contradiction
  · rintro rfl
    have h : ∀ i, exposed e y z.val m i ∈ interval b hb := z.2
    simp [pack,h]

theorem mass (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    (z : Accepted e b hb y m) :
    sampled e b T hb y m (some z) = table e b T hb y m (fun i => some (z.val i)) := by
  classical
  rw [sampled,PMF.map_apply,tsum_eq_single (fun i => some (z.val i))]
  · simp [(decode e b hb y m _ z).mpr rfl]
  · intro a ha; simp [Ne.symm (fun hh => ha ((decode e b hb y m a z).mp hh))]

theorem same (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    (z u : Accepted e b hb y m) : sampled e b T hb y m (some z) = sampled e b T hb y m (some u) := by
  rw [mass,mass,table,pi_apply,pi_apply]
  apply Finset.prod_congr rfl
  intro i _
  apply equal_accepted
  · have hh := z.2 i
    cases h : m i <;> simpa [exposed,image,h] using hh
  · have hh := u.2 i
    cases h : m i <;> simpa [exposed,image,h] using hh

theorem timeout_mass (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool) :
    sampled e b T hb y m none = (table e b T hb y m).toOuterMeasure {r | ∃ i : I, r i=none} := by
  classical
  let μ := table e b T hb y m
  have iffOn (r : I → Option (ZMod n)) (hr : r ∈ μ.support) :
      pack e b hb y m r=none ↔ ∃ i, r i=none := by
    have hs := (mem_support_pi_iff ..).mp hr
    by_cases h : ∃ i, r i=none
    · obtain ⟨i,hi⟩ := h
      simp [pack,show ¬∀ j,(r j).isSome = true from fun hh => by simpa [hi] using hh i,hi,show ∃ j,r j=none from ⟨i,hi⟩]
    · have allSome (i : I) : (r i).isSome = true := by cases hr : r i <;> simp_all
      have he (i : I) : exposed e y (fun j => (r j).getD 0) m i ∈ interval b hb := by
        cases hv : r i with
        | none => exact False.elim (h ⟨i,hv⟩)
        | some x =>
          let v : (ZMod n)ˣ := if m i then y else 1
          have hm := hs i
          rw [hv,PMF.mem_support_iff] at hm
          have hle := tryLoop_some_le (uniformOfFintype (ZMod n)) (eligible e v (interval b hb))
            (n:ENNReal)⁻¹ (by intro a ha; simp [uniformOfFintype_apply,ZMod.card]) T x
          have hx : x∈eligible e v (interval b hb) := by
            by_contra hn
            rw [if_neg hn,nonpos_iff_eq_zero] at hle
            exact hm hle
          cases hmask : m i <;> simpa [eligible,v,exposed,image,hmask,hv] using hx
      simp [pack,h,allSome,he]
  rw [sampled,PMF.map_apply,PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro r
  by_cases hr : r∈μ.support
  · simp only [Set.indicator,Set.mem_setOf_eq,eq_comm (a := none) (b := pack e b hb y m r),iffOn r hr]
  · have hz : μ r=0 := by simpa [PMF.mem_support_iff] using hr
    simp [Set.indicator,← show μ=table e b T hb y m from rfl,hz]

/-- The test may run any finite adaptive reveal strategy on its table. A
timeout contributes zero to its bounded expectation. -/
theorem normalized (e b T : ℕ) (hb : b<n) (y : (ZMod n)ˣ) (m : I → Bool)
    [Nonempty (Accepted e b hb y m)] (pay : Accepted e b hb y m → ℝ) :
    let μ := sampled e b T hb y m
    (∑ z : Accepted e b hb y m, (μ (some z)).toReal * pay z) =
      (1-(μ none).toReal)*((∑ z, pay z)/Fintype.card (Accepted e b hb y m)) := by
  classical
  let μ := sampled e b T hb y m
  let z₀ : Accepted e b hb y m := Classical.choice inferInstance
  have eq (z : Accepted e b hb y m) : (μ (some z)).toReal = (μ (some z₀)).toReal :=
    congrArg ENNReal.toReal (same e b T hb y m z z₀)
  have total : (∑ z, (μ z).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ => μ.apply_ne_top z),show (∑ z, μ z) = 1 from (tsum_fintype _).symm.trans μ.tsum_coe,ENNReal.toReal_one]
  rw [Fintype.sum_option] at total
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  change (∑ z, (μ (some z)).toReal * pay z) = _
  simp_rw [eq]
  rw [←Finset.mul_sum]
  have card : (Fintype.card (Accepted e b hb y m) : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * ∑ z,pay z) total]

theorem payoff (e b T : ℕ) (hb : b<n) (hq : n≤4*b) (y : (ZMod n)ˣ) (m : I → Bool)
    [Nonempty (Accepted e b hb y m)] (A : RevealInversion.Strategy I (Z n) (Z n)) (t : ℕ)
    (permutes : Function.Bijective (fun x : ZMod n => x^e)) :
    let f := fun z : Accepted e b hb y m => score e A t y m z.val
    ((∑ z, f z)/Fintype.card (Accepted e b hb y m)) ≤
      (∑ z, ((sampled e b T hb y m) (some z)).toReal * f z) + Fintype.card I*(3/4:ℝ)^T := by
  classical
  dsimp only
  rw [normalized]
  have clock := RSARevealTableClock.timeout e b T hb hq y m permutes
  rw [← timeout_mass] at clock
  have cap : ((sampled e b T hb y m) none).toReal ≤ Fintype.card I*(3/4:ℝ)^T := by
    have h := ENNReal.toReal_mono (by finiteness) clock
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (3/4:ℝ)^T)] using h
  have sumle : (∑ z : Accepted e b hb y m, score e A t y m z.val) ≤ Fintype.card (Accepted e b hb y m) := by
    calc _ ≤ ∑ _z : Accepted e b hb y m, (1 : ℝ) := by
           apply Finset.sum_le_sum
           intro z _; simp only [score]; split <;> norm_num
         _ = _ := by simp
  have hcard : (0:ℝ) < Fintype.card (Accepted e b hb y m) := by positivity
  have ratio := (div_le_one hcard).mpr sumle
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (sampled e b T hb y m) none)) (sub_nonneg.mpr ratio)]

end Foundations.RSARevealTableLaw
