import Definitions.Def_Foundations_RSAFDHPairedBound
import Definitions.Def_Foundations_RSARevealBounded

/-! # Randomized RSA-FDH with bounded rejection sampling
Average over both signing bits and restricted root tables. A nonunit challenge
is handled directly by public factor recovery. For a unit, spend at most T
uniform residue proposals on each of the two coordinates for each message. -/
namespace Foundations.RSAFDHPairedFinite
open RevealInversion RSARevealRange RSARevealResidues RSARevealExperiment RSARevealTableLaw
open RSAFDHPairedInverter RSAFDHPairedBound
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

noncomputable def rate (e b : ℕ) (hb : b<n) (A : Forger I n) (t : ℕ) : ℝ :=
  (∑ xs : Roots (I × Bool) e (interval b hb), ∑ bits, (honest e A t xs.val bits:ℝ)) /
    Fintype.card (Roots (I × Bool) e (interval b hb)) / Fintype.card (I → Bool)

noncomputable def trial (e b T : ℕ) (hb : b<n) (A : Forger I n) (t : ℕ) (y : Z n) : ℝ := by
  classical
  exact if hy : IsUnit y then
    (∑ bits : I → Bool, ∑ z : Accepted e b hb hy.unit (mark bits),
      ((sampled e b T hb hy.unit (mark bits)) (some z)).toReal *
        RSARevealExperiment.score e (adapt A bits) t y (mark bits) z.val) / Fintype.card (I → Bool)
    else if (ThresholdRSAThreeResidues.publicRoot e y)^e=y then 1 else 0

theorem rate_le (e b : ℕ) (hb : b<n) (A : Forger I n) (t : ℕ) : rate e b hb A t ≤ 1 := by
  unfold rate
  apply div_le_one_of_le₀ _ (by positivity)
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  calc
    _ ≤ ∑ _ : Roots (I × Bool) e (interval b hb), ∑ _ : I → Bool, (1:ℝ) :=
      Finset.sum_le_sum (fun xs _ => Finset.sum_le_sum (fun bits _ => by exact_mod_cast atMostOne e A t xs.val bits))
    _ = _ := by simp [mul_comm]

theorem fixed (p q e b T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : b<n) (width : n≤4*b)
    (A : Forger I n) (t : ℕ) (x : Z n) :
    rate e b hb A t ≤ 2*(trial e b T hb A t (x^e) + Fintype.card (I × Bool)*(3/4:ℝ)^T) := by
  classical
  have key := ThresholdRSAThreeResidues.key_law p q e hp hq hne he hn
  have power := (Finite.injective_iff_bijective (f := fun x : Z n => x^e)).mp
    (Function.LeftInverse.injective key.2)
  by_cases hx : IsUnit x
  · obtain ⟨r,rfl⟩ := hx
    let Y := interval b hb
    let C : ℝ := Fintype.card (Roots (I × Bool) e Y)
    let B : ℝ := Fintype.card (I → Bool)
    let D : ℝ := Fintype.card (I × Bool)*(3/4:ℝ)^T
    have hY : (0:Z n) ∉ Y := by intro h; simpa using ((membership b hb _).mp h).1
    have c := counted p q e hp hq hne hn he hepos A t r Y hY
    let value := fun bits (z : I × Bool → Z n) => RSARevealExperiment.score e (adapt A bits) t ((r:Z n)^e) (mark bits) z
    have castscore (bits : I → Bool) (z : I × Bool → Z n) :
        (RSAFDHPairedBound.score e A t bits ((r:Z n)^e) z:ℝ) = value bits z := by
      unfold RSAFDHPairedBound.score value RSARevealExperiment.score invert
      split <;> norm_num
    have cc : (∑ xs : Roots (I × Bool) e Y, ∑ bits, (honest e A t xs.val bits:ℝ)) ≤
        2 * ∑ bits, ∑ z : Blinders e Y ((r:Z n)^e) (mark bits), value bits z.val := by
      simp_rw [←castscore]; exact_mod_cast c
    let y := r^e
    have localBound (bits : I → Bool) :
        (∑ z : Accepted e b hb y (mark bits), value bits z.val) / C ≤
        (∑ z, ((sampled e b T hb y (mark bits)) (some z)).toReal * value bits z.val) + D := by
      haveI := RSARevealBounded.unitTable e b hb width y (mark bits) power
      have eq : (Fintype.card (Accepted e b hb y (mark bits)):ℝ)=C :=
        congrArg Nat.cast (Fintype.card_congr (reindex e Y r (mark bits)))
      rw [←eq]
      exact payoff e b T hb width y (mark bits) (adapt A bits) t power
    have tot := Finset.sum_le_sum (s:=Finset.univ) (fun bits _ => localBound bits)
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at tot
    have hh := div_le_div_of_nonneg_right cc (show 0≤C by dsimp [C]; positivity)
    rw [mul_div_assoc] at hh
    have bound := div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left tot (by norm_num)))
      (show 0≤B by dsimp [B]; positivity)
    have hB : B≠0 := by dsimp [B]; positivity
    have hy : IsUnit ((r:Z n)^e) := r.isUnit.pow _
    have eq : hy.unit=y := Units.ext hy.unit_spec
    unfold trial
    rw [dif_pos hy,eq]
    apply bound.trans_eq
    dsimp only [B]
    field_simp [hB]
    ring
  · have hy : ¬IsUnit (x^e) := fun h => hx ((isUnit_pow_iff hepos.ne').mp h)
    have root : ThresholdRSAThreeResidues.publicRoot e (x^e)=x := by
      rw [ThresholdRSAThreeResidues.publicRoot_correct p q e hp hq hn key.1 _ hy,key.2]
    rw [trial,dif_neg hy,root,if_pos rfl]
    apply (rate_le e b hb A t).trans
    have nonneg : 0 ≤ (Fintype.card (I × Bool):ℝ)*(3/4:ℝ)^T := by positivity
    linarith
end Foundations.RSAFDHPairedFinite
