import Definitions.Def_Foundations_FSMultiReplay
import Mathlib.Algebra.Ring.GeomSum

/-! # Unconditional failure probability at a saved Fiat–Shamir position
The first pass selects a position only if its continuation returns an accepting response.
Independent retries keep the saved prefix. Averaging over the first pass removes the
unknown probability of a successful continuation from the final bound. -/
namespace Foundations.FSReplayFailure
open SigabaNeo Cslib ROM FSMultiReplay Probability OracleComp
open scoped ENNReal

noncomputable def again (μ : PMF Reply) (c : Word) (n : ℕ) : PMF (Option Reply) :=
  evalWith (fun _ : Unit => μ) (retry (good c) (query ()) n)

noncomputable def failure (μ : PMF Reply) (n : ℕ) : PMF Bool :=
  μ.bind fun r => if r.2.isSome then (again μ r.1 n).map Option.isNone else PMF.pure false

theorem again_none (μ : PMF Reply) (c : Word) (n : ℕ) :
    (again μ c n).map Option.isNone true = (μ.toOuterMeasure {r | ¬good c r})^n := by
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  have eq : (Option.isNone ⁻¹' ({true} : Set Bool) : Set (Option Reply)) = {none} := by
    ext r; cases r <;> simp
  rw [eq,PMF.toOuterMeasure_apply_singleton,again,evalWith_retry_none,evalWith_query]

theorem weighted (μ : PMF Reply) (n : ℕ) (B : ℝ≥0∞) (h : ∀ c, (again μ c n).map Option.isNone true ≤ B) :
    failure μ n true ≤ μ.toOuterMeasure {r | r.2.isSome=true} * B := by
  rw [failure,PMF.bind_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro r
  by_cases e : r.2.isSome = true
  · simp only [e,ite_true,Set.indicator_of_mem (show r ∈ {r : Reply | r.2.isSome=true} from e)]
    exact mul_le_mul' le_rfl (h r.1)
  · simp [e,Set.indicator_of_notMem (show r ∉ {r : Reply | r.2.isSome=true} from e),PMF.pure_apply]

private theorem decay (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    x*(1-x)^n ≤ 1/(n+1 : ℝ) := by
  have hsum : (n+1:ℝ)*(1-x)^n ≤ ∑ i ∈ Finset.range (n+1), (1-x)^i := by
    calc _ = ∑ _i ∈ Finset.range (n+1), (1-x)^n := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i hi =>
           pow_le_pow_of_le_one (by linarith) (by linarith) (by have := Finset.mem_range.mp hi; omega))
  have bound := mul_le_mul_of_nonneg_right hsum hx
  have eq := geom_sum_mul_neg (1-x) (n+1)
  have pos : 0 ≤ (1-x)^(n+1) := pow_nonneg (by linarith) _
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

/-- A position selected by the first pass has no distinct accepting response in n fresh
replays with joint probability at most 2⁻ˡ + 1/(n+1), for every continuation law. -/
theorem bound (ℓ n : ℕ) (resume : Word → PMF (Option Word)) :
    (failure (row ℓ resume) n true).toReal ≤ 1/(2:ℝ)^ℓ+1/(n+1:ℝ) := by
  let μ := row ℓ resume
  let E : Set Reply := {r | r.2.isSome=true}
  let a := (μ.toOuterMeasure E).toReal
  let ρ := 1/(2:ℝ)^ℓ
  have ha : a ≤ 1 := Probability.PMF.toOuterMeasure_toReal_le_one _ _
  have hρ : 0 ≤ ρ := by positivity
  have cap := weighted μ n 1 (fun _ => PMF.coe_le_one _ _)
  rw [mul_one] at cap
  have cap' : (failure μ n true).toReal ≤ a := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) cap
  by_cases light : a ≤ ρ
  · exact cap'.trans (by dsimp [ρ] at light; linarith [show 0 ≤ 1/(n+1:ℝ) by positivity])
  let b := μ.toOuterMeasure {r | r.2=none}
  have ep : Eᶜ = {r | r.2=none} := by ext r; cases e : r.2 <;> simp [E,e]
  have ab : a+b.toReal=1 := by simpa only [a,b,← ep] using Probability.PMF.toOuterMeasure_toReal_add_compl μ E
  have nth := weighted μ n ((b+1/2^ℓ)^n) (fun c => by
    rw [again_none]; exact pow_le_pow_left' (per_slot ℓ resume c) n)
  have bfin : b ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have afin : μ.toOuterMeasure E ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have rfin : (1/2^ℓ : ℝ≥0∞) ≠ ⊤ := by finiteness
  have bound' := ENNReal.toReal_mono (ENNReal.mul_ne_top afin (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨bfin,rfin⟩))) nth
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_add bfin rfin,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] at bound'
  change (failure μ n true).toReal ≤ a * (b.toReal+ρ)^n at bound'
  have hx : 0 ≤ a-ρ := by linarith
  have h1 : a-ρ ≤ 1 := by linarith
  have d := decay (a-ρ) hx h1 n
  have hp : (1-(a-ρ))^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have same : b.toReal+ρ = 1-(a-ρ) := by linarith
  rw [same] at bound'
  change _ ≤ ρ+_
  nlinarith [mul_le_mul_of_nonneg_left hp hρ]

noncomputable def monitor (μ : PMF Reply) (n : ℕ) (r : Reply) :=
  if r.2.isSome then (again μ r.1 n).map Option.isNone else PMF.pure false

/-- Each position may have its own saved prefix, and those prefixes and first-run
responses may be arbitrarily correlated across positions. -/
noncomputable def joint {S : Type} {m : ℕ} (ℓ n : ℕ) (first : PMF (Fin m → S × Reply))
    (resume : Fin m → S → Word → PMF (Option Word)) :=
  first.bind fun path => Probability.PMF.pi fun i =>
    monitor (row ℓ (resume i (path i).1)) n (path i).2

theorem all_positions {S : Type} {m : ℕ} (ℓ n : ℕ) (first : PMF (Fin m → S × Reply))
    (prefixLaw : Fin m → PMF S) (resume : Fin m → S → Word → PMF (Option Word))
    (marginal : ∀ i, first.map (fun path => path i) =
      (prefixLaw i).bind fun s => (row ℓ (resume i s)).map fun r => (s,r)) :
    (joint ℓ n first resume).toOuterMeasure {v | ∃ i, v i=true} ≤
      m * ENNReal.ofReal (1/(2:ℝ)^ℓ+1/(n+1:ℝ)) := by
  let B := ENNReal.ofReal (1/(2:ℝ)^ℓ+1/(n+1:ℝ))
  have coordinate (i : Fin m) : ((joint ℓ n first resume).map (fun v => v i)) true ≤ B := by
    have eq := congrArg (fun ν : PMF (S × Reply) =>
      ν.bind (fun w => monitor (row ℓ (resume i w.1)) n w.2)) (marginal i)
    simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def] at eq
    simp only [joint,PMF.map_bind,Probability.PMF.pi_map_eval]
    rw [eq]
    apply Probability.PMF.bind_apply_le_on_support
    intro s _
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr (bound ℓ n (resume i s))
  change _ ≤ m*B
  rw [show {v : Fin m → Bool | ∃ i, v i=true} = ⋃ i : Fin m, {v | v i=true} by ext; simp]
  calc _ ≤ ∑' i : Fin m, (joint ℓ n first resume).toOuterMeasure {v | v i=true} :=
          MeasureTheory.measure_iUnion_le _
       _ ≤ ∑' _i : Fin m, B := by
          apply ENNReal.tsum_le_tsum
          intro i
          change (joint ℓ n first resume).toOuterMeasure ((fun v => v i) ⁻¹' {true}) ≤ _
          rw [← PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply_singleton]
          exact coordinate i
       _ = _ := by simp [tsum_fintype]

end Foundations.FSReplayFailure
