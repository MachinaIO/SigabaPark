import Definitions.Def_Foundations_BLSArithmetic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# A monoid model of the implemented pairing target

The coefficient ring is the quadratic algebra with i² = −1. A six-coordinate
vector represents a polynomial modulo w⁶−ξ. Degree-two parameters embed
in the constant coordinate. The order argument uses the checked qth power
and nonidentity tests and does not require division in either algebra.
-/
namespace Foundations.Pairing.Target
open SigabaNeo.Lattices.Algo

variable (P : Pairing.Params)

abbrev K := QuadraticAlgebra (ZMod P.p) (-1) 0

def embed (x : F2) : K P := ⟨x.1,x.2⟩

theorem embed_add (x y : F2) : embed P (F2.add P.p x y) = embed P x + embed P y := by
  ext <;> simp [embed,F2.add,ZMod.natCast_mod]

theorem embed_mul (hp : 0 < P.p) (x y : F2) :
    embed P (F2.mul P.p x y) = embed P x * embed P y := by
  ext <;> simp [embed,F2.mul,CurveModel.cast_sub _ _ _ hp,ZMod.natCast_mod] <;> ring

theorem embed_zero : embed P (0,0) = 0 := by ext <;> simp [embed]
theorem embed_one : embed P (1,0) = 1 := by ext <;> simp [embed]

structure Vec where
  c : Fin 6 → K P

theorem vec_ext {x y : Vec P} (h : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

def unit : Vec P := ⟨![1,0,0,0,0,0]⟩

def prod (x y : Vec P) : Vec P := ⟨![
  x.c 0*y.c 0 + embed P P.xi*(x.c 1*y.c 5 + x.c 2*y.c 4 + x.c 3*y.c 3 + x.c 4*y.c 2 + x.c 5*y.c 1),
  x.c 0*y.c 1 + x.c 1*y.c 0 + embed P P.xi*(x.c 2*y.c 5 + x.c 3*y.c 4 + x.c 4*y.c 3 + x.c 5*y.c 2),
  x.c 0*y.c 2 + x.c 1*y.c 1 + x.c 2*y.c 0 + embed P P.xi*(x.c 3*y.c 5 + x.c 4*y.c 4 + x.c 5*y.c 3),
  x.c 0*y.c 3 + x.c 1*y.c 2 + x.c 2*y.c 1 + x.c 3*y.c 0 + embed P P.xi*(x.c 4*y.c 5 + x.c 5*y.c 4),
  x.c 0*y.c 4 + x.c 1*y.c 3 + x.c 2*y.c 2 + x.c 3*y.c 1 + x.c 4*y.c 0 + embed P P.xi*(x.c 5*y.c 5),
  x.c 0*y.c 5 + x.c 1*y.c 4 + x.c 2*y.c 3 + x.c 3*y.c 2 + x.c 4*y.c 1 + x.c 5*y.c 0]⟩

instance : Monoid (Vec P) where
  one := unit P
  mul := prod P
  one_mul x := by
    change prod P (unit P) x = x
    apply vec_ext; funext i; fin_cases i <;> simp [prod,unit]
  mul_one x := by
    change prod P x (unit P) = x
    apply vec_ext; funext i; fin_cases i <;> simp [prod,unit]
  mul_assoc x y z := by
    change prod P (prod P x y) z = prod P x (prod P y z)
    apply vec_ext; funext i; fin_cases i <;> simp [prod] <;> ring

def image (x : Ext) : Vec P :=
  ⟨fun i => if i.val < P.n then embed P (Params.coeff x i.val) else 0⟩

theorem image_one : image P (P.lift 1) = 1 := by
  change image P (P.lift 1) = unit P
  apply vec_ext; funext i
  cases h : P.sextic <;> fin_cases i <;>
    norm_num [image,unit,Params.lift,Params.lift2,Params.coeffs,Params.n,h,
      Params.coeff,List.range_succ,embed,ZMod.natCast_mod] <;> rfl

theorem image_mul (hp : 0 < P.p) (x y : Ext) :
    image P (P.mul x y) = image P x * image P y := by
  change image P (P.mul x y) = prod P (image P x) (image P y)
  apply vec_ext; funext i
  cases h : P.sextic <;> fin_cases i <;>
    norm_num [image,prod,Params.mul,Params.coeffs,Params.n,h,List.range_succ,
      Params.coeff,embed_add,embed_mul P hp,embed_zero] <;> ring


def Reduced (x : Ext) : Prop :=
  x.length = P.n ∧ ∀ j < P.n, (Params.coeff x j).1 < P.p ∧ (Params.coeff x j).2 < P.p

theorem coeff_tab (f : ℕ → F2) (j : ℕ) (hj : j < P.n) :
    Params.coeff (P.coeffs f) j = f j := by
  simp [Params.coeff,Params.coeffs,List.getElem?_eq_getElem,hj]

theorem reduced_one (hp : 0 < P.p) : Reduced P (P.lift 1) := by
  constructor
  · simp [Params.lift,Params.lift2,Params.coeffs]
  · intro j hj
    unfold Params.lift Params.lift2
    rw [coeff_tab _ _ _ hj]
    split <;> exact ⟨by first | exact Nat.mod_lt _ hp | exact hp,hp⟩

theorem reduced_mul (hp : 0 < P.p) (x y : Ext) : Reduced P (P.mul x y) := by
  constructor
  · simp [Params.mul,Params.coeffs]
  · intro j hj
    unfold Params.mul
    rw [coeff_tab _ _ _ hj]
    let f := fun i =>
      let a := F2.mul P.p (Params.coeff x i) (Params.coeff y ((j+P.n-i)%P.n))
      if i ≤ j then a else F2.mul P.p a P.xi
    let step := fun (s : F2) (i : ℕ) => F2.add P.p s (f i)
    have loop (l : List ℕ) (s : F2) (h : s.1 < P.p ∧ s.2 < P.p) :
        (l.foldl step s).1 < P.p ∧ (l.foldl step s).2 < P.p := by
      induction l generalizing s with
      | nil => exact h
      | cons i l ih => exact ih (step s i) ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
    exact loop _ _ ⟨hp,hp⟩

theorem image_injective {x y : Ext} (hx : Reduced P x) (hy : Reduced P y)
    (eq : image P x = image P y) : x = y := by
  apply List.ext_getElem (hx.1.trans hy.1.symm)
  intro j h1 h2
  have hj : j < P.n := hx.1 ▸ h1
  have hn : P.n ≤ 6 := by cases h : P.sextic <;> simp [Params.n,h]
  let i : Fin 6 := ⟨j,hj.trans_le hn⟩
  have h := congrArg (fun z : Vec P => z.c i) eq
  simp only [image,i,hj,ite_true] at h
  have bounds := hx.2 j hj
  have bounds' := hy.2 j hj
  have hre := congrArg (fun z : K P => z.re.val) h
  have him := congrArg (fun z : K P => z.im.val) h
  simp only [embed,ZMod.val_natCast_of_lt bounds.1,ZMod.val_natCast_of_lt bounds.2,
    ZMod.val_natCast_of_lt bounds'.1,ZMod.val_natCast_of_lt bounds'.2] at hre him
  have pair := Prod.ext hre him
  simpa [Params.coeff,List.getElem?_eq_getElem,h1,h2] using pair

theorem reduced_pow (hp : 0 < P.p) (x : Ext) (n : ℕ) : Reduced P (P.pow x n) := by
  let step := fun (s : Ext) (b : Bool) =>
    if b then P.mul (P.mul s s) x else P.mul s s
  have loop (l : List Bool) (s : Ext) (hs : Reduced P s) : Reduced P (l.foldl step s) := by
    induction l generalizing s with
    | nil => exact hs
    | cons b l ih =>
      apply ih
      cases b <;> apply reduced_mul P hp
  exact loop _ _ (reduced_one P hp)

theorem image_pow (hp : 0 < P.p) (x : Ext) (n : ℕ) : image P (P.pow x n) = image P x ^ n := by
  let step := fun (s : Ext) (b : Bool) =>
    if b then P.mul (P.mul s s) x else P.mul s s
  have loop (l : List Bool) :
      image P (l.reverse.foldl step (P.lift 1)) = (image P x)^val l := by
    induction l with
    | nil => exact (image_one P).trans (pow_zero _).symm
    | cons b bs ih =>
      simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      cases b <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,image_mul P hp,ih,
        val_cons,Bool.toNat_false,Bool.toNat_true,zero_add,two_mul,pow_add,Nat.one_add,pow_succ]
  change image P ((DLog.bitsLE _ n).reverse.foldl step (P.lift 1)) = _
  rw [loop,DHM.bitsLE_eq_toBits,ModArith.toBits_lt_val Nat.lt_log2_self]

theorem reduced_gen (hp : 0 < P.p) : Reduced P P.gtGen := by
  unfold Params.gtGen Params.gen2 Params.pair
  dsimp only
  apply reduced_pow P hp

/-- The qth-power/nonidentity checks put the generator at exact order
q in a monoid. All powers computed by the implementation are canonical. -/
theorem powers_eq_iff (h : P.check = true) (s t : ℕ) :
    P.pow P.gtGen s = P.pow P.gtGen t ↔ s%P.q = t%P.q := by
  obtain ⟨_,_,hne,hqth⟩ := Params.orders_of_check h
  obtain ⟨hp,hq⟩ := Params.primes_of_check h
  let _ : Fact P.q.Prime := ⟨hq⟩
  let z := image P P.gtGen
  have eq1 : z ^ P.q = 1 := by rw [←image_pow P hp.pos,hqth,image_one]
  have ne1 : z ≠ 1 := fun hz => hne (image_injective P (reduced_gen P hp.pos)
    (reduced_one P hp.pos) (hz.trans (image_one P).symm))
  have ord := orderOf_eq_prime eq1 ne1
  have finite : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨P.q,hq.pos,eq1⟩
  have model := finite.pow_inj_mod (n := s) (m := t)
  rw [ord] at model
  rw [← model]
  change _ ↔ (image P P.gtGen)^s = (image P P.gtGen)^t
  rw [←image_pow P hp.pos,←image_pow P hp.pos]
  exact ⟨congrArg _,image_injective P (reduced_pow P hp.pos _ _) (reduced_pow P hp.pos _ _)⟩

theorem faithful (C : Certified.Params) : BLSArithmetic.TargetFaithful C := by
  intro s r a
  rw [powers_eq_iff C.val C.property.1,Nat.mod_eq_of_lt s.isLt]

end Foundations.Pairing.Target
