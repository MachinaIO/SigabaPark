import Definitions.Def_Foundations_RSARevealTableLaw
import Definitions.Def_Foundations_RSARevealKeyGame

/-! # Repeated RSA advantage with finite blinder scans

Use at most T trials at each slot of the public reveal simulation and abort
if a slot times out. The expected adaptive inversion score on the generated
table pays at most |I|(3/4)^T relative to the ideal restricted-table game.
Nonunit challenges use the original factoring branch without sampling. -/
namespace Foundations.RSARevealBounded
open RevealInversion RSARevealRange RSARevealResidues RSARevealExperiment RSARevealMask RSARevealTableLaw
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

noncomputable def finiteSingle (Q e b T : ℕ) (hb : b<n) (A : Strategy I (Z n) (Z n)) (t : ℕ) (y : Z n) : ℝ := by
  classical
  exact if h : IsUnit y then (∑ u : I → Fin (Q+1),
    ∑ z : Accepted e b hb h.unit (flag Q u),
      ((sampled e b T hb h.unit (flag Q u)) (some z)).toReal * score e A t y (flag Q u) z.val) /
      Fintype.card (I → Fin (Q+1))
    else if (ThresholdRSAThreeResidues.publicRoot e y)^e=y then 1 else 0

theorem unitTable (e b : ℕ) (hb : b<n) (hq : n≤4*b) (y : (Z n)ˣ) (mask : I → Bool)
    (power : Function.Bijective (fun x : Z n => x^e)) : Nonempty (Accepted e b hb y mask) := by
  classical
  have hp : 0<n := NeZero.pos n
  have h₁ : (1:Z n) ∈ interval b hb := by
    apply (membership ..).mpr
    have : (1:ℕ)<n := by omega
    rw [← Nat.cast_one (R := Z n),ZMod.val_natCast_of_lt this]
    omega
  have existsSlot (i : I) : ∃ x : Z n, image e (if mask i then y else 1) x=1 :=
    ((if mask i then y else 1 : (Z n)ˣ).mulRight.bijective.comp power).surjective 1
  choose z hz using existsSlot
  refine ⟨⟨z,fun i => ?_⟩⟩
  have he := hz i
  cases h : mask i <;> simp [h,image] at he <;> simpa [exposed,h,he] using h₁

theorem defect (Q e b T : ℕ) (hb : b<n) (hq : n≤4*b) (A : Strategy I (Z n) (Z n))
    (t : ℕ) (y : Z n) (power : Function.Bijective (fun x : Z n => x^e)) :
    single Q e A t (interval b hb) y ≤ finiteSingle Q e b T hb A t y + Fintype.card I*(3/4:ℝ)^T := by
  classical
  by_cases hy : IsUnit y
  · obtain ⟨k,rfl⟩ := hy
    have hu : IsUnit (k:Z n) := k.isUnit
    have hu' : hu.unit = k := Units.ext hu.unit_spec
    simp only [single,if_pos hu,finiteSingle,dif_pos hu]
    have localBound (u : I → Fin (Q+1)) := @payoff I _ _ n _ e b T hb hq k (flag Q u)
      (unitTable e b hb hq k (flag Q u) power) A t power
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Fin (Q+1)))) (fun u _ => localBound u)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    have hnum : 0 < (Fintype.card (I → Fin (Q+1)) : ℝ) := by positivity
    have hh := div_le_div_of_nonneg_right total hnum.le
    rw [add_div,mul_div_cancel_left₀ _ hnum.ne'] at hh
    rw [hu']
    exact hh
  · simp [single,finiteSingle,hy,show 0≤(Fintype.card I:ℝ)*(3/4:ℝ)^T by positivity]

theorem security (p q e Q b T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : b<n) (hwidth : n≤4*b)
    (A : Strategy I (Z n) (Z n)) (t : ℕ)
    (budget : ∀ (xs : Roots I e (interval b hb)) i v l,
      run A (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),l) →
        (l.map Prod.fst).toFinset.card≤Q) :
    repeated e A t (interval b hb) ≤ 2.72*(Q+1)*
      (((∑ y : Z n, finiteSingle Q e b T hb A t y)/n) + Fintype.card I*(3/4:ℝ)^T) := by
  have key := ThresholdRSAThreeResidues.key_law p q e hp hq hne he hn
  have power := (Finite.injective_iff_bijective (f := fun x : Z n => x^e)).mp
    (Function.LeftInverse.injective key.2)
  have hz : (0:Z n)∉interval b hb := by intro h; simpa using ((membership ..).mp h).1
  apply (RSARevealSampling.all_challenges p q e Q hp hq hne hn he hepos A t _ hz budget).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Z n)))
    (fun y _ => defect Q e b T hb hwidth A t y power)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at total
  have hnum : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hh := div_le_div_of_nonneg_right total hnum.le
  rwa [add_div,mul_div_cancel_left₀ _ hnum.ne'] at hh

open RSARevealKeyGame
variable {R : Type} [Fintype R] [Nonempty R]

noncomputable def rate (l e : ℕ) (hl : 0<l) (t Q T : ℕ) (A : Driver I R) (k : Pair l e) (r : R) :=
  (∑ y : Z (modulus k), finiteSingle (n := modulus k) Q e (bound l) T (widths hl k.2).1 (A (modulus k) r) t y) / modulus k

theorem keys (l e Q t T : ℕ) (hl : 0<l) (hepos : 0<e) (hkeys : (RSA.primePairs l e).Nonempty)
    (A : Driver I R) (budget : ∀ (k : Pair l e) (r : R) (xs : Roots I e (targets hl k)) i v log,
      run (A (modulus k) r) (fun j => (xs.val j)^e) (fun j => some (xs.val j)) t []=some ((i,v),log) →
        (log.map Prod.fst).toFinset.card≤Q) :
    (∑ k : Pair l e, ∑ r : R, realRate l e hl t A k r) / ((RSA.primePairs l e).card*Fintype.card R:ℝ) ≤
      2.72*(Q+1)*((∑ k : Pair l e, ∑ r : R, rate l e hl t Q T A k r) /
        ((RSA.primePairs l e).card*Fintype.card R:ℝ) + Fintype.card I*(3/4:ℝ)^T) := by
  let δ := (Fintype.card I:ℝ)*(3/4:ℝ)^T
  have point (k : Pair l e) (r : R) : realRate l e hl t A k r ≤ 2.72*(Q+1)*(rate l e hl t Q T A k r+δ) := by
    have facts := RSATDF.MachAssembly.primePairs_facts k.2
    have hc := ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).1).2.2.mul_right
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).2).2.2)
    exact security (n := modulus k) _ _ _ _ _ T facts.1 facts.2.1 facts.2.2.1 rfl hc hepos
      (widths hl k.2).1 (widths hl k.2).2 _ _ (budget k r)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Pair l e))) (fun k _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset R)) (fun r _ => point k r))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have hc : Fintype.card (Pair l e) = (RSA.primePairs l e).card := Fintype.card_coe _
  rw [hc] at total
  have pos : (0:ℝ)<(RSA.primePairs l e).card * Fintype.card R := by
    exact mul_pos (by exact_mod_cast hkeys.card_pos) (by positivity)
  have hh := div_le_div_of_nonneg_right total pos.le
  apply hh.trans_eq
  dsimp only [δ]
  field_simp

end Foundations.RSARevealBounded
