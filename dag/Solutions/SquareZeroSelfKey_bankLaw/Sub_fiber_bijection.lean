import Definitions.Def_SquareZeroSelfKey
import Mathlib.Tactic

open Polynomial SquareZeroSelfKey
variable {R : Type} [CommRing R]

noncomputable section
theorem affine (h : R[X]) (a s : R) (hz : (s-a)^2=0) :
    h.eval s = constantPart h a+s*slope h a := by
  have hh := Polynomial.eval_add_of_sq_eq_zero h a (s-a) hz
  rw [show a+(s-a)=s by ring] at hh
  rw [hh]; unfold constantPart slope
  ring

def rawCoins (a s g : R) (f : R[X]) (top : Bool) : R ≃ R where
  toFun H := H-slope (target g f top) a-(if top then g*f.eval s else 0)
  invFun A := A+(if top then g*f.eval s else 0)+slope (target g f top) a
  left_inv _ := by simp
  right_inv _ := by simp

theorem exact_row (a s g H e : R) (f : R[X]) (top : Bool) (hz : (s-a)^2=0) :
    transformed s a H e (target g f top) =
    native s (f.eval s) g e (rawCoins a s g f top H) top := by
  have hh := affine (target g f top) a s hz
  cases top <;> apply Prod.ext
  all_goals simp only [transformed,native,rawCoins,Bool.false_eq_true,ite_false,ite_true,
    Equiv.coe_fn_mk,sub_zero,sub_add_cancel]
  all_goals simp only [target,Bool.false_eq_true,ite_false,ite_true,eval_mul,eval_C,eval_X,eval_neg] at hh ⊢
  all_goals first | rfl | linear_combination -hh | linear_combination hh

def bankCoins {I : Type} (a s : R) (g : I → R) (f : I → R[X]) (top : I → Bool) :
    (I → R) ≃ (I → R) := Equiv.piCongrRight fun i ↦ rawCoins a s (g i) (f i) (top i)

theorem native_bank {I : Type} (a s : R) (g H e : I → R) (f : I → R[X]) (top : I → Bool)
    (hz : (s-a)^2=0) :
    (fun i ↦ transformed s a (H i) (e i) (target (g i) (f i) (top i))) =
    (fun i ↦ native s ((f i).eval s) (g i) (e i) (bankCoins a s g f top H i) (top i)) := by
  funext i; exact exact_row a s (g i) (H i) (e i) (f i) (top i) hz

def shuffle (a L K : R) : R × R ≃ R × R where
  toFun p := (p.1-L,p.2+a*p.1+K)
  invFun p := (p.1+L,p.2-a*(p.1+L)-K)
  left_inv p := by ext <;> simp <;> ring
  right_inv p := by ext <;> simp <;> ring

theorem balanced [Fintype R] (D : R → Bool) (h e : R) (flip : ∀ x, D (x+h)= !D x) :
    2 * Fintype.card {x : R // D (x+e)=false} = Fintype.card R := by
  classical
  let eqv : {x : R // D (x+e)=false} ≃ {x : R // ¬D (x+e)=false} := {
    toFun := fun z ↦ ⟨z.val+h,by rw [add_right_comm,flip,z.property]; decide⟩
    invFun := fun z ↦ ⟨z.val-h,by
      have hv := flip ((z.val-h)+e)
      rw [show (z.val-h+e)+h=z.val+e by abel] at hv
      have hp := z.property
      cases hv' : D (z.val-h+e) <;> simp_all⟩
    left_inv := fun z ↦ by ext; simp
    right_inv := fun z ↦ by ext; simp }
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_subtype_compl] at hc
  have le := Fintype.card_subtype_le (fun x : R ↦ D (x+e)=false)
  omega

theorem binary_flip (x : ZMod (2^38)) : binaryDecode (x+2^37)= !binaryDecode x := by
  have hx : x.val < 2^38 := ZMod.val_lt x
  have hv : ((2^37 : ZMod (2^38))).val=2^37 := by decide
  apply Bool.eq_iff_iff.mpr
  simp only [binaryDecode,ZMod.val_add,hv,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem zero_count (e : ZMod (2^38)) :
    Fintype.card {s : ZMod (2^38) // binaryDecode (s+e)=false}=2^37 := by
  have h := balanced binaryDecode (2^37) e binary_flip
  rw [ZMod.card] at h
  omega

theorem bounded_noise (E U : Int) (hE : -1≤E ∧ E≤1)
    (hU : -(2^18)≤U ∧ U<2^18) :
    -786432 ≤ (2^19)*E+U ∧ (2^19)*E+U ≤ 786431 := by omega


/-- A header lift A+pJ and source equality B=tA+E modulo p are enough.
The correction term vanishes already in the target ring. -/
theorem lift_real (a t A J E k U d p : R) (h : d*p=0) :
    a*(A+p*J)+d*(t*A+E+p*k)+U=(a+d*t)*(A+p*J)+(d*E+U) := by
  calc
    _ = (a+d*t)*(A+p*J)+(d*E+U)+(d*p)*(k-t*J) := by ring
    _ = _ := by rw [h]; ring

theorem square_ideal (u d p k : R) (hd : d=p*k) (hq : d*p=0) : (d*u)^2=0 := by
  calc
    _ = d*d*u^2 := by ring
    _ = (d*p)*k*u^2 := by rw [hd]; ring
    _ = 0 := by rw [hq]; ring

theorem translated_fibers {S T V : Type} (equiv : S ≃ T) (f : S → V) (g : T → V)
    (h : ∀ x, f x=g (equiv x)) (v : V) :
    Nat.card {x : S // f x = v} = Nat.card {y : T // g y = v} := by
  apply Nat.card_congr
  exact {toFun := fun x ↦ ⟨equiv x.val,(h x.val).symm.trans x.property⟩
         invFun := fun y ↦ ⟨equiv.symm y.val,by rw [h,equiv.apply_symm_apply]; exact y.property⟩
         left_inv := fun x ↦ by ext; simp
         right_inv := fun y ↦ by ext; simp}

theorem exact_native_counts {I : Type} (a s : R) (g e : I → R) (f : I → R[X]) (top : I → Bool)
    (hz : (s-a)^2=0) (view : I → R × R) :
    Nat.card {H : I → R // (fun i ↦ transformed s a (H i) (e i) (target (g i) (f i) (top i))) = view} =
    Nat.card {A : I → R // (fun i ↦ native s ((f i).eval s) (g i) (e i) (A i) (top i)) = view} :=
  translated_fibers (bankCoins a s g f top) _ _ (fun H ↦ native_bank a s g H e f top hz) view

theorem solution {I : Type} (a s : R) (g e : I → R) (f : I → R[X]) (top : I → Bool)
    (hz : (s-a)^2=0) (view : I → R × R) (L K : I → R) :
    (Nat.card {H : I → R // (fun i ↦ transformed s a (H i) (e i) (target (g i) (f i) (top i))) = view} =
      Nat.card {A : I → R // (fun i ↦ native s ((f i).eval s) (g i) (e i) (A i) (top i)) = view}) ∧
    (∃ perm : (I → R × R) ≃ (I → R × R), ∀ x i,
      perm x i = ((x i).1-L i,(x i).2+a*(x i).1+K i)) ∧
    (∀ (t A J E k U d p : R), d*p=0 →
      a*(A+p*J)+d*(t*A+E+p*k)+U=(a+d*t)*(A+p*J)+(d*E+U)) ∧
    (∀ (u d p k : R), d=p*k → d*p=0 → (d*u)^2=0) ∧
    (∀ (E U : Int), -1≤E ∧ E≤1 → -(2^18)≤U ∧ U<2^18 →
      -786432 ≤ (2^19)*E+U ∧ (2^19)*E+U ≤ 786431) ∧
    (∀ z : ZMod (2^38), Fintype.card {x : ZMod (2^38) // binaryDecode (x+z)=false}=2^37) := by
  refine ⟨exact_native_counts a s g e f top hz view, ?_, lift_real a, square_ideal,
    bounded_noise, zero_count⟩
  exact ⟨Equiv.piCongrRight (fun i ↦ shuffle a (L i) (K i)), fun _ _ ↦ rfl⟩

end
