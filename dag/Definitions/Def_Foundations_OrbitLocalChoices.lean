import Definitions.Def_Foundations_RandomMapDetector
import Mathlib.Data.Fintype.Pi

/-! Counting fixed maps permitted by local transition rules. Even randomized
partitions supported on these maps can be far from the uniform-map experiment. -/
namespace Foundations.OrbitLocalChoices
variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Allowed (a : X → Finset X) := {f : X → X // ∀ x, f x ∈ a x}

def assignments (a : X → Finset X) : Allowed a ≃ ((x : X) → ↥(a x)) where
  toFun f x := ⟨f.1 x,f.2 x⟩
  invFun v := ⟨fun x => v x,fun x => (v x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exact_count (a : X → Finset X) : Nat.card (Allowed a)=∏ x,(a x).card := by
  rw [Nat.card_congr (assignments a),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp

theorem transition_gap (t : ℕ) (moves : Fin t → X → X) :
    let a := fun x => Finset.univ.image (fun i => moves i x)
    Nat.card (Allowed a) ≤ t^(Fintype.card X) ∧
    Fintype.card X^Fintype.card X-t^Fintype.card X ≤
      Nat.card {f : X → X // ∃ x, f x ∉ a x} := by
  classical
  intro a
  have b : Nat.card (Allowed a) ≤ t^Fintype.card X := by
    rw [exact_count]
    calc
      _ ≤ ∏ _ : X,t := Finset.prod_le_prod' (fun x _ =>
        (Finset.card_image_le).trans (by simp))
      _ = _ := by simp
  refine ⟨b,?_⟩
  let good := fun f : X → X => ∀ x,f x∈a x
  have e : {f : X → X // ¬good f} ≃ {f : X → X // ∃ x,f x∉a x} :=
    Equiv.subtypeEquivProp (by funext f; apply propext; simp [good])
  have split := Fintype.card_subtype_compl (p:=good)
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,split,Fintype.card_fun]
  have h : Fintype.card {f : X → X // good f} ≤ t^Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using b
  omega
/-- Translation by a generator is among the possible local rules, but visits
the whole cyclic group before returning. This separates allowed transitions
from the uniform-map collision hypothesis. -/
theorem cycle (q m : ℕ) [NeZero q] (small : m<q) (x : ZMod q) :
    (RandomMapDetector.run (fun z : ZMod q => z+1) x m).met=false := by
  let f := fun z : ZMod q => z+1
  have it (k : ℕ) : f^[k] x=x+(k : ZMod q) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih];simp [f,add_assoc]
  cases flag : (RandomMapDetector.run f x m).met with
  | false => rfl
  | true =>
    obtain ⟨k,pos,le,e⟩ := (RandomMapDetector.invariant f x m).2.2.2.mp flag
    rw [it,it,add_right_inj,Nat.cast_mul,Nat.cast_ofNat,two_mul] at e
    have z : (k : ZMod q)=0 := by apply add_left_cancel (a:=(k : ZMod q));simpa using e.symm
    have div := (ZMod.natCast_eq_zero_iff k q).mp z
    have := Nat.le_of_dvd pos div
    omega
end Foundations.OrbitLocalChoices
