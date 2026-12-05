import Definitions.Def_Foundations_EncodedPRF
import CslibFrontier.Probability.Uniform

/-! # Parallel indexed XOR universal hashing (Theorem 7.6)
An optional block at each position covers every word of length at most L.
Taking the additive group of bit vectors makes the group sum bitwise XOR.
The test queries precisely the occupied positions of the two messages. -/
namespace Foundations.HashIndexedXor
open Cslib SigabaNeo EncodedPRF
variable {X Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup Y] [DecidableEq Y]

def positions {L : ℕ} (w : Fin L → Option X) : Finset (Fin L × X) :=
  Finset.univ.filter (fun p => w p.1 = some p.2)

theorem positions_inj {L : ℕ} : Function.Injective (positions (X := X) (L := L)) := by
  intro u v h
  have eq (i : Fin L) (x : X) : u i = some x ↔ v i = some x := by
    have := Finset.ext_iff.mp h (i,x)
    simpa [positions] using this
  funext i
  cases hu : u i with
  | some x => exact ((eq i x).mp hu).symm
  | none =>
    cases hv : v i with
    | none => rfl
    | some x => exact False.elim (by have := (eq i x).mpr hv; simp_all)

theorem position_count {L : ℕ} (w : Fin L → Option X) : (positions w).card ≤ L := by
  have h : (positions w).card ≤ (Finset.univ : Finset (Fin L)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst (by simp)
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change i=j at eq; subst j
    simp [positions] at hx hy
    exact Prod.ext rfl (Option.some.inj (hx.symm.trans hy))
  simpa using h

def sumHom {ι : Type} (S : Finset ι) : (ι → Y) →+ Y where
  toFun f := ∑ i ∈ S, f i
  map_zero' := by simp
  map_add' := by intro f g; simp [Finset.sum_add_distrib]

theorem onto {ι : Type} [DecidableEq ι] (S T : Finset ι) (hn : S ≠ T) :
    Function.Surjective ((sumHom (Y := Y) S - sumHom (Y := Y) T : (ι → Y) →+ Y)) := by
  classical
  have evaluate (A : Finset ι) (i : ι) (y : Y) :
      sumHom A (Pi.single i y) = if i ∈ A then y else 0 := by
    simp only [sumHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.single_apply]
    simp
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra! h; exact hn (Finset.ext h)
  intro y
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun h => hi (iff_of_true hs h)
    exact ⟨Pi.single i y,by simp [evaluate,hs,ht]⟩
  · have ht : i ∈ T := by by_contra h; exact hi (iff_of_false hs h)
    exact ⟨Pi.single i (-y),by simp [evaluate,hs,ht]⟩

theorem ideal_probability {L : ℕ} [Fintype Y] (u v : Fin L → Option X) (hne : u ≠ v) :
    prob (Probability.PMF.uniformOfFintype ((Fin L × X) → Y))
      (fun f => sumHom (positions u) f = sumHom (positions v) f) = 1/(Fintype.card Y : ℝ) := by
  let d := sumHom (Y := Y) (positions u) - sumHom (Y := Y) (positions v)
  have law := Probability.PMF.uniformOfFintype_map_addHom d
    (onto (positions u) (positions v) (fun eq => hne (positions_inj eq)))
  have event : {f | sumHom (Y := Y) (positions u) f = sumHom (positions v) f} = d ⁻¹' {0} := by
    ext f; simp [d,sub_eq_zero]
  unfold prob
  rw [event,←PMF.toOuterMeasure_map_apply,law,PMF.toOuterMeasure_apply_singleton,
    Probability.PMF.uniformOfFintype_apply]
  simp [one_div]

def scan {ι : Type} (done : Y → Tree ι Y) : List ι → Y → Tree ι Y
  | [], z => done z
  | x::xs,z => .liftBind x (fun y => scan done xs (z+y))

theorem scan_law {ι : Type} (g : ι → Y) (done : Y → Tree ι Y) (xs : List ι) (z : Y) :
    transcript g (scan done xs z) =
      ((transcript g (done (z+(xs.map g).sum))).1,
       xs++(transcript g (done (z+(xs.map g).sum))).2) := by
  induction xs generalizing z with
  | nil => simp [scan]
  | cons a xs ih =>
    change ((transcript g (scan done xs (z+g a))).1,a::(transcript g (scan done xs (z+g a))).2) = _
    rw [ih]; simp [add_assoc]

noncomputable def test {L : ℕ} (u v : Fin L → Option X) : Tree (Fin L × X) Y :=
  scan (fun a => scan (fun b => .pure (decide (a=b))) (positions v).toList 0) (positions u).toList 0

theorem test_law {L : ℕ} (g : Fin L × X → Y) (u v : Fin L → Option X) :
    transcript g (test u v) = (decide (sumHom (positions u) g = sumHom (positions v) g),
      (positions u).toList ++ (positions v).toList) := by
  rw [test,scan_law,scan_law]
  have hp (v : Bool) : transcript g (.pure v) = (v,[]) := rfl
  simp [hp,sumHom]
  exact ⟨rfl,rfl⟩

end Foundations.HashIndexedXor
