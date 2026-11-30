import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.BitString.SubsetSum
import CslibFrontier.Probability.PMF.Uniform

/-! A coordinate randomization for the subset-sum generator in §3.7.2.
Add a fresh random mask to one weight and add it to the target if the guessed
seed bit is one. A correct guess produces a fresh planted public instance,
while a wrong guess produces independent uniform weights and target. -/
namespace Foundations.SubsetSumMask
open Cslib Cslib.BitString.SubsetSum Cslib.Probability.PMF
variable {n q : ℕ} [NeZero q]

def transform (i : Fin n) (g : Bool) (a : Fin n → ZMod q) (t z : ZMod q) :=
  (a+Pi.single i z,t+if g then z else 0)

theorem masked_hash (a : Fin n → ZMod q) (s : Fin n → Bool) (i : Fin n) (z : ZMod q) :
    BitString.SubsetSum.hash (a+Pi.single i z) s = BitString.SubsetSum.hash a s + if s i then z else 0 := by
  classical
  simp only [BitString.SubsetSum.hash,Pi.add_apply,ite_add_zero,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

def shear (i : Fin n) : ((Fin n → ZMod q) × ZMod q) ≃ ((Fin n → ZMod q) × ZMod q) where
  toFun v := (v.1+Pi.single i v.2,v.2)
  invFun v := (v.1-Pi.single i v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp

theorem planted (s : Fin n → Bool) (i : Fin n) :
    (uniformOfFintype ((Fin n → ZMod q) × ZMod q)).map
      (fun v => transform i (s i) v.1 (BitString.SubsetSum.hash v.1 s) v.2) =
      (uniformOfFintype (Fin n → ZMod q)).map (fun a => (a,BitString.SubsetSum.hash a s)) := by
  let f := fun v : (Fin n → ZMod q) × ZMod q => (v.1,BitString.SubsetSum.hash v.1 s)
  have e : (fun v : (Fin n → ZMod q) × ZMod q => transform i (s i) v.1 (BitString.SubsetSum.hash v.1 s) v.2) =
      f ∘ shear i := by funext v; simp [transform,f,shear,masked_hash]
  rw [e,← PMF.map_comp,uniformOfFintype_map_equiv]
  change ((uniformOfFintype _).map ((fun a => (a,BitString.SubsetSum.hash a s)) ∘ Prod.fst)) = _
  rw [← PMF.map_comp,uniformOfFintype_prod_map_fst]

theorem uniform_wrong (s : Fin n → Bool) (i : Fin n) :
    (uniformOfFintype ((Fin n → ZMod q) × ZMod q)).map
      (fun v => transform i (!(s i)) v.1 (BitString.SubsetSum.hash v.1 s) v.2) =
      uniformOfFintype ((Fin n → ZMod q) × ZMod q) := by
  classical
  let T : ((Fin n → ZMod q) × ZMod q) →+ ((Fin n → ZMod q) × ZMod q) := {
    toFun := fun v => transform i (!(s i)) v.1 (BitString.SubsetSum.hash v.1 s) v.2
    map_zero' := by ext <;> simp [transform,BitString.SubsetSum.hash]
    map_add' := by
      rintro ⟨a,z⟩ ⟨b,w⟩
      apply Prod.ext
      · change (a+b)+Pi.single i (z+w) = _
        rw [Pi.single_add]; change _ = (a+Pi.single i z)+(b+Pi.single i w); abel
      · cases h : s i <;> simp [transform,BitString.SubsetSum.hash,Pi.add_apply,ite_add_zero,Finset.sum_add_distrib,h] <;> abel }
  apply uniformOfFintype_map_addHom T
  rintro ⟨a,t⟩
  cases h : s i
  · let z := t-BitString.SubsetSum.hash a s
    refine ⟨(a+Pi.single i (-z),z),?_⟩
    apply Prod.ext
    · simp [T,transform,← add_assoc,add_assoc,← Pi.single_add]
    · simp [T,transform,masked_hash,h,z]
  · let z := BitString.SubsetSum.hash a s-t
    refine ⟨(a+Pi.single i (-z),z),?_⟩
    apply Prod.ext
    · simp [T,transform,add_assoc,← Pi.single_add]
    · simp [T,transform,masked_hash,h,z]
end Foundations.SubsetSumMask
