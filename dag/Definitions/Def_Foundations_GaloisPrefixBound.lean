import Definitions.Def_Foundations_GaloisHashedIV

/-! Section 9.7. Bound tagPrefix authentication and shared high counter bits
by enumerating the untransmitted suffix in the concrete GHASH field. -/
namespace Foundations.GaloisPrefixBound
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisLengths
open GaloisConcreteEncoding GaloisHashedIV

def coordinates (t u : ℕ) (hw : t+u=128) : BitString 128 ≃ BitString t × BitString u :=
  (Equiv.arrowCongr ((finSumFinEquiv.trans (finCongr hw)).symm) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

noncomputable def tagPrefix (t u : ℕ) (hw : t+u=128) (x : R) := (coordinates t u hw (bits x)).1

theorem first_bit (t u : ℕ) (hw : t+u=128) (x : R) (i : Fin t) :
    tagPrefix t u hw x i = bits x ⟨i.val,by omega⟩ := by
  change bits x ((finCongr hw) (finSumFinEquiv (Sum.inl i))) = _
  congr 1

theorem union_bound {X J : Type} [Fintype J] (μ : PMF X) (P : X → Prop) (E : J → X → Prop)
    (cover : ∀ x, P x → ∃ j, E j x) (r : ℝ) (hr : 0≤r) (h : ∀ j, prob μ (E j)≤r) :
    prob μ P ≤ (Fintype.card J : ℝ)*r := by
  classical
  have sub : {x | P x} ⊆ ⋃ j, {x | E j x} := fun x hx => Set.mem_iUnion.mpr (cover x hx)
  have he := (μ.toOuterMeasure.mono sub).trans
    (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure (fun j => {x | E j x}))
  have h' (j : J) : μ.toOuterMeasure {x | E j x} ≤ ENNReal.ofReal r :=
    (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hr).mpr (h j)
  have H := he.trans (Finset.sum_le_sum (fun j _ => h' j))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  unfold prob
  calc
    _ ≤ ((Fintype.card J : ENNReal)*ENNReal.ofReal r).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) H
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hr]

theorem project {X : Type} (μ : PMF X) (f : X → R) (t u : ℕ) (hw : t+u=128)
    (tag : BitString t) (D : ℕ) (point : ∀ a, prob μ (fun x => f x=a) ≤ (D:ℝ)/2^128) :
    prob μ (fun x => tagPrefix t u hw (f x)=tag) ≤ (D:ℝ)/2^t := by
  let e := bits.toEquiv.trans (coordinates t u hw)
  have h := union_bound μ (fun x => tagPrefix t u hw (f x)=tag)
    (fun s : BitString u => fun x => f x=e.symm (tag,s))
    (fun x hx => ⟨(e (f x)).2,e.symm_apply_eq.mpr (by exact Prod.ext hx.symm rfl) |>.symm⟩)
    ((D:ℝ)/2^128) (by positivity) (fun s => point _)
  rw [BitString.card,Nat.cast_pow,Nat.cast_ofNat] at h
  apply h.trans_eq
  rw [← hw,pow_add]
  field_simp

theorem altered (t u : ℕ) (hw : t+u=128) (x y : Input) (hne : x≠y)
    (old : R) (tag : BitString t) :
    prob (uniformOfFintype R) (fun k => tagPrefix t u hw
      (digest block.toEmbedding lengthBlock.toEmbedding k y +
      (old-digest block.toEmbedding lengthBlock.toEmbedding k x))=tag) ≤
      ((max (blocks x) (blocks y)+1:ℕ):ℝ)/2^t := by
  apply project
  intro a
  have eq : (fun k => digest block.toEmbedding lengthBlock.toEmbedding k y +
      (old-digest block.toEmbedding lengthBlock.toEmbedding k x)=a) =
    (fun k => digest block.toEmbedding lengthBlock.toEmbedding k x -
      digest block.toEmbedding lengthBlock.toEmbedding k y=old-a) := by
    funext k
    apply propext
    constructor <;> intro h <;> linear_combination -h
  rw [eq]
  exact probability _ _ card x y hne _

end Foundations.GaloisPrefixBound
