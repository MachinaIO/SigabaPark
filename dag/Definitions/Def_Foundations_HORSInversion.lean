import Definitions.Def_Foundations_HORST
import Definitions.Def_Foundations_RevealInversion

/-! # A single-challenge inverter for HORS

Boneh–Shoup §14.4. The first phase chooses a message after seeing the public
key. The second sees exactly the selected preimages. For a new valid forgery
the inverter targets the least unopened index in its support. An independent
uniform planted index therefore gives the factor n. -/
namespace Foundations.HORST
open scoped BigOperators
variable {I M X Y : Type} [LinearOrder I] [DecidableEq M] [DecidableEq Y]

structure OneQuery (P : M → Finset I) (X Y : Type) where
  ask : (I → Y) → M
  forge : (pk : I → Y) → ((i : P (ask pk)) → X) → (m : M) × ((i : P m) → X)

variable (P : M → Finset I) (f : X → Y) (A : OneQuery P X Y)

def selected (xs : I → X) :=
  let pk := f ∘ xs
  let m := A.ask pk
  A.forge pk (sign P xs m)

noncomputable def winningIndex (xs : I → X) : Option I := by
  classical
  exact let v := selected P f A xs
        let new := P v.1 \ P (A.ask (f ∘ xs))
        if h : new.Nonempty ∧ verify P f (f ∘ xs) v.1 v.2 then some (new.min' h.1) else none

noncomputable def finishTrial (pk : I → Y) (opening : (i : P (A.ask pk)) → X) (j : I) : Option X := by
  classical
  exact let m := A.ask pk
        let v := A.forge pk opening
        let new := P v.1 \ P m
        if h : new.Nonempty ∧ verify P f pk v.1 v.2 then
          if hmin : new.min' h.1 = j then
            some (v.2 ⟨j,(Finset.mem_sdiff.mp (hmin ▸ new.min'_mem h.1)).1⟩)
          else none
        else none

noncomputable def trial (pk : I → Y) (xs : I → X) (j : I) : Option X := by
  classical
  exact if j ∈ P (A.ask pk) then none else finishTrial P f A pk (sign P xs (A.ask pk)) j

noncomputable def inverter (challenge : Y) (xs : I → X) (j : I) : Option X :=
  trial P f A (Function.update (f ∘ xs) j challenge) xs j

theorem isSome_win (ell : ℕ) (hw : ∀ m, (P m).card = ell) (hi : Function.Injective P)
    (xs : I → X) :
    (winningIndex P f A xs).isSome ↔ (selected P f A xs).1 ≠ A.ask (f ∘ xs) ∧
      verify P f (f ∘ xs) (selected P f A xs).1 (selected P f A xs).2 := by
  classical
  have hn : (P (selected P f A xs).1 \ P (A.ask (f ∘ xs))).Nonempty ↔
      (selected P f A xs).1 ≠ A.ask (f ∘ xs) := by
    constructor
    · rintro ⟨i,h⟩ he; simpa [he] using h
    · intro h
      obtain ⟨i,hn⟩ := new_index P ell hw hi h
      exact ⟨i,Finset.mem_sdiff.mpr ⟨i.2,hn⟩⟩
  unfold winningIndex
  dsimp only
  split <;> simp_all

theorem hit (y : X) (xs : I → X) (j : I) :
    RevealInversion.wins f (f y) (inverter P f A (f y) xs j) ↔
      winningIndex P f A (Function.update xs j y) = some j := by
  classical
  let vs := Function.update xs j y
  let pk := f ∘ vs
  have he : Function.update (f ∘ xs) j (f y) = pk := by
    funext i; by_cases h : i = j <;> simp [pk,vs,Function.comp_def,Function.update_apply,h]
  rw [inverter,he]
  change RevealInversion.wins f (f y) (trial P f A pk xs j) ↔ winningIndex P f A vs = some j
  unfold trial winningIndex selected
  dsimp only
  change _ ↔ (if h : (P (A.forge pk (sign P vs (A.ask pk))).1 \ P (A.ask pk)).Nonempty ∧
      verify P f pk _ (A.forge pk (sign P vs (A.ask pk))).2 then some ((P (A.forge pk (sign P vs (A.ask pk))).1 \ P (A.ask pk)).min' h.1) else none) = some j
  by_cases hj : j ∈ P (A.ask pk)
  · rw [if_pos hj]
    split <;> rename_i h
    · have hm := (P (A.forge pk (sign P vs (A.ask pk))).1 \ P (A.ask pk)).min'_mem h.1
      have hn := (Finset.mem_sdiff.mp hm).2
      simp only [Option.some.injEq,RevealInversion.wins,Option.any_none,Bool.false_eq_true,false_iff]
      exact fun e => hn (e ▸ hj)
    · simp [RevealInversion.wins]
  · have hs : sign P xs (A.ask pk) = sign P vs (A.ask pk) := by
      funext i
      have hne : (i : I) ≠ j := fun e => hj (e ▸ i.2)
      exact (Function.update_of_ne hne y xs).symm
    rw [if_neg hj,hs]
    unfold finishTrial
    dsimp only
    split <;> rename_i h
    · split <;> rename_i eq
      · have hV := h.2 ⟨j,(Finset.mem_sdiff.mp (eq ▸ Finset.min'_mem _ h.1)).1⟩
        change f _ = f (Function.update xs j y j) at hV
        simpa [RevealInversion.wins,eq] using hV
      · simp [RevealInversion.wins,eq]
    · simp [h,RevealInversion.wins]

theorem count [Fintype I] [Fintype X] :
    (∑ j : I, ∑ z : X × (I → X),
      if RevealInversion.wins f (f z.1) (inverter P f A (f z.1) z.2 j) then 1 else 0) =
    ∑ z : X × (I → X), if (winningIndex P f A z.2).isSome then (1 : ℕ) else 0 := by
  classical
  calc _ = ∑ j : I, ∑ z : X × (I → X), if winningIndex P f A z.2 = some j then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              simp_rw [hit P f A]
              exact (RevealInversion.exchange (X := X) j).sum_comp (fun z =>
                if winningIndex P f A z.2 = some j then (1 : ℕ) else 0)
       _ = _ := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro z _
              cases h : winningIndex P f A z.2 <;> simp
/-- Together with `isSome_win`, this normalizes the counting identity for a uniformly sampled finite adversary seed. -/
theorem advantage [Fintype I] [Fintype X] {R : Type} [Fintype R] [Nonempty R] [Nonempty I] [Nonempty X]
    (drivers : R → OneQuery P X Y) :
    let good := ∑ r : R, ∑ xs : I → X, if (winningIndex P f (drivers r) xs).isSome then (1 : ℕ) else 0
    let inv := ∑ r : R, ∑ j : I, ∑ z : X × (I → X),
      if RevealInversion.wins f (f z.1) (inverter P f (drivers r) (f z.1) z.2 j) then (1 : ℕ) else 0
    (good : ℚ) / (Fintype.card R * Fintype.card (I → X)) =
      Fintype.card I * ((inv : ℚ) /
        (Fintype.card R * Fintype.card I * Fintype.card X * Fintype.card (I → X))) := by
  classical
  let g := fun r => ∑ xs : I → X, if (winningIndex P f (drivers r) xs).isSome then (1 : ℕ) else 0
  let b := fun r => ∑ j : I, ∑ z : X × (I → X),
    if RevealInversion.wins f (f z.1) (inverter P f (drivers r) (f z.1) z.2 j) then (1 : ℕ) else 0
  have he (r) : b r = Fintype.card X * g r := by
    unfold b
    rw [count P f (drivers r),Fintype.sum_prod_type]
    simp [g]
  change ((∑ r, g r : ℕ) : ℚ) / _ = _ * (((∑ r, b r : ℕ) : ℚ) / _)
  simp_rw [he]
  rw [← Finset.mul_sum]
  push_cast
  field_simp

end Foundations.HORST
