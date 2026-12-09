import Definitions.Def_Foundations_BLSGroupROM
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The transcript marking probability for BLS

Boneh–Shoup Theorems 15.1 and 15.2, equations (15.9) and (15.13).
For an independently marked finite domain and a fixed transcript, every
distinct signed message must be unmarked and one fresh message must be
marked. The exact product law counts repeated signing queries only once.
The book's numerical constant is uniform in the signing-query cap.
-/
namespace Foundations.BLSMarking
open Cslib
open scoped BigOperators

def allowable {I : Type} [DecidableEq I] (signed : Finset I) (fresh i : I) : Set Bool :=
  if i = fresh then {true} else if i ∈ signed then {false} else Set.univ

theorem mark_mass {I : Type} [Fintype I] [DecidableEq I] (μ : PMF Bool)
    (signed : Finset I) (fresh : I) (h : fresh ∉ signed) :
    (Probability.PMF.pi (fun _ : I => μ)).toOuterMeasure
      {f | ∀ i, f i ∈ allowable signed fresh i} =
      μ true * (μ false)^signed.card := by
  rw [Probability.PMF.toOuterMeasure_pi_forall]
  have factor (i : I) :
      μ.toOuterMeasure (allowable signed fresh i) =
        (if i = fresh then μ true else 1) * (if i ∈ signed then μ false else 1) := by
    by_cases hf : i = fresh
    · subst i; simp [allowable,h]
    · by_cases hs : i ∈ signed <;> simp [allowable,hf,hs]
      simpa [tsum_fintype,add_comm] using μ.tsum_coe
  simp_rw [factor]
  rw [Finset.prod_mul_distrib]
  simp

/-- Lower bound for the embedding probability when each coordinate is
marked with probability 1/(Q+1) and there are s distinct signing queries. -/
theorem coron_bound (Q s : ℕ) (hs : s ≤ Q) :
    1 ≤ (2.72 : ℝ) * (Q+1) *
      ((1 / ((Q:ℝ)+1)) * (1 - 1 / ((Q:ℝ)+1)) ^ s) := by
  by_cases hz : Q = 0
  · subst Q
    have := Nat.eq_zero_of_le_zero hs
    subst s
    norm_num
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hp : 0 < (Q:ℝ)+1 := by positivity
  have hbase : 1 - 1/((Q:ℝ)+1) = (1 + (Q:ℝ)⁻¹)⁻¹ := by field_simp; ring
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + (Q:ℝ)⁻¹)
    (by linarith [Real.add_one_le_exp (Q:ℝ)⁻¹] : 1 + (Q:ℝ)⁻¹ ≤ Real.exp (Q:ℝ)⁻¹) Q
  rw [← Real.exp_nat_mul] at h
  have hscale : (Q:ℝ) * (Q:ℝ)⁻¹ = 1 := by field_simp
  rw [hscale] at h
  have hb : (1 + (Q:ℝ)⁻¹)^s ≤ (2.72 : ℝ) := by
    calc
      _ ≤ (1 + (Q:ℝ)⁻¹)^Q := pow_le_pow_right₀ (by linarith [inv_nonneg.mpr hQ.le]) hs
      _ ≤ Real.exp 1 := h
      _ ≤ _ := by linarith [Real.exp_one_lt_d9]
  rw [hbase, inv_pow]
  have hpos : 0 < (1+(Q:ℝ)⁻¹)^s := by positivity
  calc
    1 ≤ (2.72 : ℝ) / (1+(Q:ℝ)⁻¹)^s := (one_le_div hpos).mpr hb
    _ = _ := by field_simp

noncomputable def rate (Q : ℕ) : NNReal := 1 / ((Q : NNReal)+1)

theorem rate_le (Q : ℕ) : rate Q ≤ 1 := by
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  simp

noncomputable def coin (Q : ℕ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (rate Q : ENNReal) else ((1-rate Q : NNReal) : ENNReal))
    (by simp [← ENNReal.coe_add,rate_le,add_comm])

abbrev Transcript (I : Type) := Option (I × Finset I)

def eligible {I : Type} (Q : ℕ) : Transcript I → Prop
  | none => False
  | some (fresh,signed) => fresh ∉ signed ∧ signed.card ≤ Q

open Classical in
noncomputable def post {I : Type} [Fintype I] [DecidableEq I] (Q : ℕ) :
    Transcript I → PMF Bool
  | none => PMF.pure false
  | some (fresh,signed) => (Probability.PMF.pi (fun _ : I => coin Q)).map
      fun f => decide (eligible Q (some (fresh,signed)) ∧ ∀ i, f i ∈ allowable signed fresh i)

theorem transcript_loss {I : Type} [Fintype I] [DecidableEq I]
    (Q : ℕ) (D : PMF (Transcript I)) :
    prob D (eligible Q) ≤ 2.72*((Q:ℝ)+1) * prob (D.bind (post Q)) (· = true) := by
  let C : ℝ := 2.72*((Q:ℝ)+1)
  have hc : 0 < C := by dsimp [C]; positivity
  have h := Probability.PMF.toOuterMeasure_bind_ge_mul D (post Q) {t | eligible Q t}
    {b | b = true} (s₁ := prob D (eligible Q)) (s₂ := 1/C) (by positivity) le_rfl
  have step : ∀ t ∈ D.support, t ∈ {t | eligible Q t} →
      1/C ≤ (((post Q t).toOuterMeasure {b | b = true}).toReal) := by
    rintro (_|⟨f,S⟩) _ he
    · exact False.elim he
    · classical
      change eligible Q (some (f,S)) at he
      rw [post,PMF.toOuterMeasure_map_apply]
      have ev : (fun u : I → Bool => decide (eligible Q (some (f,S)) ∧ ∀ i, u i ∈ allowable S f i)) ⁻¹' {b : Bool | b = true} = {u : I → Bool | ∀ i, u i ∈ allowable S f i} := by
        ext u
        simp [Set.mem_preimage,he]
      rw [ev,mark_mass _ _ _ he.1,ENNReal.toReal_mul,ENNReal.toReal_pow]
      have hm := coron_bound Q S.card he.2
      simp only [coin,PMF.ofFintype_apply,ite_true,Bool.false_eq_true,ite_false,
        ENNReal.coe_toReal,NNReal.coe_sub (rate_le Q),NNReal.coe_one, rate,NNReal.coe_div,
        NNReal.coe_add,NNReal.coe_natCast] 
      exact (div_le_iff₀ hc).mpr (by simpa [C,mul_comm] using hm)
  have he := h step
  change prob D (eligible Q) ≤ C * _
  rw [mul_comm, ← div_le_iff₀ hc]
  change prob D (eligible Q) / C ≤ ((D.bind (post Q)).toOuterMeasure _).toReal
  simpa only [div_eq_mul_inv,one_mul] using he

end Foundations.BLSMarking
