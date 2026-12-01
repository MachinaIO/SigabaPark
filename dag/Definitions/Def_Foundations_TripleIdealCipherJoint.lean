import Definitions.Def_Foundations_TripleIdealCipherTableAverage
import Definitions.Def_Foundations_TripleIdealCipherTranscriptDistance
import Definitions.Def_Foundations_TripleIdealCipherRotations

/-! Averaging the relative transcript estimate over the public family and
the frozen standard permutation gives a bound for a fixed triple of keys. -/
namespace Foundations.TripleIdealCipher.Joint
open PermutationDomains Frozen Alignment PartialMatch Observed AdaptiveAtoms Twisted Heavy Rotations TableAverage Cslib.Probability.PMF
variable {A B K X : Type}
theorem mono [Fintype A] {f g : A → ℝ} (h : ∀ a, f a≤g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)
theorem add [Fintype A] (f g : A → ℝ) : mean (fun a => f a+g a)=mean f+mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]
theorem commute [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun a => mean (f a))=mean (fun b => mean (fun a => f a b)) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm];ring
theorem gap [Fintype A] (f g : A → ℝ) :
    |mean f-mean g| ≤ mean (fun a => |f a-g a|) := by
  simp only [mean,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_nonneg (by positivity : 0≤(Fintype.card A:ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)
theorem split [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (f : Tables (Option K) X → ℝ) :
    mean f=mean (fun S => mean (fun p => f (withStandard S p))) := by
  let e : (Equiv.Perm X × Tables K X) ≃ Tables (Option K) X := (Equiv.piOptionEquivProd (β := fun _ : Option K => Equiv.Perm X)).symm
  rw [← equiv e f,prod]
  congr 1;funext S;congr 1;funext p;apply congrArg f;funext u;cases u <;> rfl

variable [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X] [Nonempty X]
def problem (S : Equiv.Perm X) (ks : Keys K) (H : ℝ) (t : List (Entry (Option K) X)) :=
  anyPath S ks t ∨ H < (hits ks (publicOnly t):ℝ)

theorem fixed (ks : Fin 3 ↪ K) (ask : Ask (Option K) X) (q : ℕ) (H : ℝ)
    (test : List (Entry (Option K) X) → Prop) :
    |experiment id ask q test-real (Rotations.triple ks) ask q test| ≤
    2*H^2/Fintype.card X + mean (fun S => mean (fun p => bit
      (problem S (Rotations.triple ks) H (log ask (withStandard S p) q)))) := by
  classical
  let f (p : Tables (Option K) X) := bit (test (log ask p q))
  let b (S : Equiv.Perm X) (p : Tables (Option K) X) :=
    bit (problem S (Rotations.triple ks) H (log ask p q))
  let L := 2*H^2/Fintype.card X
  have hi : experiment id ask q test=mean f := by rw [experiment,mass]; rfl
  have hr : real (Rotations.triple ks) ask q test=mean (fun p => f (conditioned (ks 0) (ks 1) (ks 2) p)) := by
    rw [Rotations.triple,real_law _ _ _ (ks.injective.ne (by decide)) (ks.injective.ne (by decide)),mass];rfl
  have localBound (S : Equiv.Perm X) (other : Tables K X) :
      |mean (fun v => f (tables ks S other v))-
       mean (fun v => f (tables ks S other (fun i => edge v i (rotate i))))| ≤ L+
       mean (fun v => b S (tables ks S other v)) := by
    have h := TranscriptDistance.conditioned ks S other ask q H {t | test t}
    dsimp only at h
    simp only [PMF.toOuterMeasure_map_apply,mass] at h
    apply h.trans
    apply add_le_add le_rfl
    apply mono
    intro v
    apply (show ∀ P Q : Prop, (P→Q) → bit P ≤ bit Q by intro P Q h;unfold bit;split_ifs <;> simp_all) 
    rintro (hp|hh)
    · exact Or.inl (detected ks S _ hp)
    · exact Or.inr (lt_of_lt_of_le hh (by exact_mod_cast Rotations.count ks S _))
  have each (S : Equiv.Perm X) :
      |mean (fun p => f (withStandard S p)) -
       mean (fun p => f (conditioned (ks 0) (ks 1) (ks 2) (withStandard S p)))| ≤
      L+mean (fun p => b S (withStandard S p)) := by
    rw [← independent ks S f,← constrained ks S f]
    apply (gap ..).trans
    apply (mono (localBound S)).trans_eq
    rw [add,const,independent]
  rw [hi,hr,split f,split (fun p => f (conditioned (ks 0) (ks 1) (ks 2) p))]
  apply (gap ..).trans
  apply (mono each).trans_eq
  rw [add,const]

end Foundations.TripleIdealCipher.Joint
