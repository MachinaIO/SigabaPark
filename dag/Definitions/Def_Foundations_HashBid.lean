import Definitions.Def_Foundations_HKDFChain
import Mathlib.Data.ZMod.Basic

/-! # Salted hash commitments and the public auction update in §8.12 -/
namespace Foundations.HashBid
open Cslib Cslib.Probability

variable {R M C : Type}

def commit (H : M × R → C) (m : M) (r : R) := H (m,r)
def accepts (H : M × R → C) (c : C) (p : M × R) := c = H p

theorem binding (H : M × R → C) (a b : M × R) (c : C)
    (hm : a.1 ≠ b.1) (ha : accepts H c a) (hb : accepts H c b) :
    a ≠ b ∧ H a = H b := ⟨fun e => hm (congrArg Prod.fst e),ha.symm.trans hb⟩

def shifted {G : Type} [Add G] (δ : G) (p : C × G) := (p.1,δ+p.2)
def weak {G : Type} [Add G] (h : R → C) (g : R → G) (m : G) (r : R) :=
  shifted m (h r,g r)

theorem weak_binding {G : Type} [AddCommGroup G] (h : R → C) (g : R → G)
    (m n : G) (r s : R) (hm : m ≠ n) (he : weak h g m r = weak h g n s) :
    r ≠ s ∧ h r = h s := by
  refine ⟨?_,congrArg Prod.fst he⟩
  rintro rfl
  exact hm (add_right_cancel (show m + g r = n + g r from congrArg Prod.snd he))

theorem update {G : Type} [AddCommGroup G] (h : R → C) (g : R → G) (m δ : G) (r : R) :
    shifted δ (weak h g m r) = weak h g (m+δ) r := by simp [weak,shifted,add_assoc,add_left_comm]

variable {G : Type} [AddCommGroup G] [Fintype G]
noncomputable def masked (coins : PMF R) (h : R → C) : PMF (C × G) :=
  coins.bind fun r => (PMF.uniformOfFintype G).map (Prod.mk (h r))

theorem masked_shift (coins : PMF R) (h : R → C) (m : G) :
    (masked coins h).map (shifted m) = masked coins h := by
  rw [masked,PMF.map_bind]
  apply congrArg (PMF.bind coins)
  funext r
  rw [PMF.map_comp]
  calc _ = ((PMF.uniformOfFintype G).map (Equiv.addLeft m)).map (Prod.mk (h r)) := by
             rw [PMF.map_comp]; rfl
       _ = _ := by rw [PMF.uniformOfFintype_map_equiv]

noncomputable def accept (coins : PMF (C × G)) (D : C × G → Bool) := ((coins.map D) true).toReal

theorem hiding_bound (coins : PMF R) (h : R → C) (g : R → G) (D : C × G → Bool) (m n : G) :
    let real := coins.map (fun r => (h r,g r))
    let ideal := masked coins h
    |accept (coins.map (weak h g m)) D - accept (coins.map (weak h g n)) D| ≤
      |accept real (D ∘ shifted m) - accept ideal (D ∘ shifted m)| +
      |accept real (D ∘ shifted n) - accept ideal (D ∘ shifted n)| := by
  intro real ideal
  have eqR (x : G) : accept (coins.map (weak h g x)) D = accept real (D ∘ shifted x) := by
    simp [accept,real,weak,PMF.map_comp,Function.comp_def]
  have eqI (x : G) : accept ideal (D ∘ shifted x) = accept ideal D := by
    unfold accept
    rw [← PMF.map_comp,masked_shift]
  rw [eqR,eqR,eqI,eqI]
  exact abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (accept ideal D)])

theorem higher {q : ℕ} [NeZero q] (b : ZMod q) (hb : b.val+1 < q) :
    b.val < (b+1).val := by
  have hq : 1 < q := by omega
  rw [ZMod.val_add,ZMod.val_one'' (by omega : q ≠ 1),Nat.mod_eq_of_lt hb]
  omega

end Foundations.HashBid
