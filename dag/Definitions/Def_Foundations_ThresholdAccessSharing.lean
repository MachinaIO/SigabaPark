import Definitions.Def_Foundations_PrimeShamir

/-! Construction 22.1 (p. 977). Each authorized set receives an independent
additive splitting of the same secret. Subtracting the sum of all pads at one
designated party gives the uniform affine sharing while permitting a uniform
rectangular coin type. -/
namespace Foundations.ThresholdAccessSharing
open Cslib.Probability.PMF
variable {q N : ℕ} [Fact q.Prime]
abbrev Family (N : ℕ) := Finset (Finset (Fin N))
abbrev Coins (q : ℕ) {N : ℕ} (A : Family N) := A → Fin N → ZMod q
abbrev Slots {N : ℕ} (A : Family N) (i : Fin N) := {S : A // i ∈ S.val}

def row {A : Family N} (h : ∀ S : A, S.val.Nonempty) (a : ZMod q) (r : Coins q A)
    (S : A) (i : Fin N) : ZMod q :=
  r S i + if i = S.val.min' (h S) then a - ∑ j ∈ S.val,r S j else 0

def share {A : Family N} (h : ∀ S : A, S.val.Nonempty) (a : ZMod q) (r : Coins q A)
    (i : Fin N) (S : Slots A i) := row h a r S.val i

theorem correct {A : Family N} (h : ∀ S : A, S.val.Nonempty) (a : ZMod q) (r : Coins q A)
    (S : A) : (∑ i : S.val, share h a r i ⟨S,i.property⟩) = a := by
  change (∑ i : S.val, row h a r S i) = a
  rw [Finset.sum_coe_sort]
  simp [row,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.min'_mem]

noncomputable def view {A : Family N} (h : ∀ S : A, S.val.Nonempty) (a : ZMod q)
    (L : Finset (Fin N)) : PMF ((i : L) → Slots A i → ZMod q) :=
  (uniformOfFintype (Coins q A)).map fun r i => share h a r i

theorem privacy {A : Family N} (h : ∀ S : A, S.val.Nonempty) (L : Finset (Fin N))
    (hu : ∀ S : A, ¬ S.val ⊆ L) (a b : ZMod q) : view h a L = view h b L := by
  classical
  choose missing hmem hout using fun S : A => Finset.not_subset.mp (hu S)
  let δ : Coins q A := fun S => Pi.single (missing S) (b-a)
  have hs (S : A) : ∑ j ∈ S.val, δ S j = b-a := by simp [δ,Pi.single_apply,hmem]
  have he (r : Coins q A) (i : L) (S : Slots A i) :
      share h a r i S = share h b (r+δ) i S := by
    have hn : (i : Fin N) ≠ missing S.val := fun eq => hout _ (eq ▸ i.property)
    have hi : δ S.val i = 0 := by simp [δ,Pi.single_apply,hn]
    simp only [share,row,Pi.add_apply,hi,add_zero,Finset.sum_add_distrib,hs]
    split <;> ring
  unfold view
  have ht := uniformOfFintype_map_equiv (Equiv.addRight δ)
  conv_rhs => rw [← ht,PMF.map_comp]
  congr 1
  funext r i S
  exact he r i S

end Foundations.ThresholdAccessSharing
