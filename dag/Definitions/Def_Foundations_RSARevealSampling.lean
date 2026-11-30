import Definitions.Def_Foundations_RSARevealExperiment

/-! # Accepted blinder sampling and the all-residue RSA advantage

The bounded rejection scan keeps its original blinder. Pushing this scan
through the RSA image permutation yields exactly the restricted-image scan,
including its timeout outcome. Conditional on success its mass is constant
on accepted blinders. The final comparison averages the ideal restricted
experiment over a uniformly sampled RSA challenge. -/
namespace Foundations.RSARevealSampling
open Cslib.Probability.PMF RSATDF RSARevealRange RSARevealResidues RSARevealExperiment RevealInversion
open scoped ENNReal BigOperators
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]

def eligible (e : ℕ) (u : (Z n)ˣ) (Y : Finset (Z n)) :=
  Finset.univ.filter (fun z => image e u z ∈ Y)

theorem sample_law (e : ℕ) (u : (Z n)ˣ) (Y : Finset (Z n)) (T : ℕ) :
    (tryLoop (uniformOfFintype (Z n)) (eligible e u Y) T).map (Option.map (image e u)) =
    tryLoop (trial e u) Y T := by
  induction T with
  | zero => simp [tryLoop_zero]
  | succ T ih =>
    rw [tryLoop_succ,tryLoop_succ,tryStep,tryStep,trial,PMF.map_bind,PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro x _
    by_cases h : image e u x∈Y <;> simp [eligible,h,Function.comp_def] <;> exact ih

theorem equal_accepted (e : ℕ) (u : (Z n)ˣ) (Y : Finset (Z n)) (T : ℕ) (x y : Z n)
    (hx : image e u x∈Y) (hy : image e u y∈Y) :
    tryLoop (uniformOfFintype (Z n)) (eligible e u Y) T (some x) =
    tryLoop (uniformOfFintype (Z n)) (eligible e u Y) T (some y) := by
  let c := uniformOfFintype (Z n)
  let E := eligible e u Y
  have mass (v : Z n) (h : image e u v∈Y) :
      (∑' a, if a∈E then c a * (PMF.pure (some a) : PMF (Option (Z n))) (some v) else 0) = (n:ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single v]
    · simp [E,eligible,h,c,uniformOfFintype_apply,ZMod.card]
    · intro a ha; split_ifs <;> simp [PMF.pure_apply,Ne.symm ha]
  change tryLoop c E T _ = tryLoop c E T _
  induction T with
  | zero => simp [tryLoop_zero]
  | succ T ih => rw [tryLoop_succ,tryStep_apply,tryStep_apply,mass _ hx,mass _ hy,ih]

theorem clock (e b T : ℕ) (u : (Z n)ˣ) (hi : Function.Bijective (image e u)) (hb : b<n) (hq : n≤4*b) :
    (tryLoop (uniformOfFintype (Z n)) (eligible e u (interval b hb)) T none).toReal ≤ (3/4:ℝ)^T := by
  have h := congrArg (fun μ : PMF (Option (Z n)) => μ none) (sample_law e u (interval b hb) T)
  rw [PMF.map_apply,tsum_eq_single none] at h
  · simp only [Option.map_none,ite_true] at h
    rw [h,failure _ _ _ _ hi hb]
    have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
    have hq' : (n:ℝ)≤4*b := by exact_mod_cast hq
    have hb' : (b:ℝ)≤n := by exact_mod_cast hb.le
    apply pow_le_pow_left₀ (by have := (div_le_one hn).mpr hb'; linarith)
    have : (1/4 : ℝ)≤b/n := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  · rintro (_|x) h <;> simp_all

theorem all_challenges (p q e Q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Strategy I (Z n) (Z n)) (t : ℕ) (Y : Finset (Z n)) (hY : 0∉Y)
    (hQ : ∀ (xs : Roots I e Y) i v l, run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t [] =
      some ((i,v),l) → (l.map Prod.fst).toFinset.card ≤ Q) :
    repeated e A t Y ≤ 2.72*(Q+1)*((∑ y : Z n, single Q e A t Y y)/(n:ℝ)) := by
  classical
  have key := ThresholdRSAThreeResidues.key_law p q e hp hq hne he hn
  have bij := (Finite.injective_iff_bijective (f := fun x : Z n => x^e)).mp
    (Function.LeftInverse.injective key.2)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Z n))) (fun x _ =>
    normalized p q e Q hp hq hne hn he hepos A t x Y hY hQ)
  have perm : (∑ x : Z n, single Q e A t Y (x^e)) = ∑ y, single Q e A t Y y :=
    (Equiv.ofBijective _ bij).sum_comp (single Q e A t Y)
  rw [← Finset.mul_sum,perm] at hsum
  have hn' : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  rw [mul_div_assoc',le_div_iff₀ hn']
  simpa [ZMod.card,mul_comm (repeated e A t Y)] using hsum

end Foundations.RSARevealSampling
