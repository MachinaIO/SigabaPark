import Definitions.Def_Foundations_QuadraticPairingFE
import Definitions.Def_Foundations_AttributePairingCipher
/-! # Public-key encryption for the two-vector quadratic pairing construction
Encrypt a constant-augmented vector on both sides to support polynomials of
degree at most two. Correctness of raw twist addition and multiplication on
the generated subgroup is an explicit implementation obligation. -/
namespace Foundations.QuadraticPairingCipher
open Pairing PairingFunctionalEvaluation QuadraticPairingFE BLSArithmetic
variable (P : Certified.Params) {I : Type}
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
structure Public (I : Type) where
  s : I → BasePoint
  t : I → TwistPoint
def publicKey (s t : I → F P) : Public I := ⟨fun i => source P (s i),fun i => twist P (t i)⟩
def leftMix (a b : F P) (S : BasePoint) :=
  P.val.curve.add (source P a) (P.val.curve.smul b.val S)
def rightMix (a b : F P) (T : TwistPoint) :=
  P.val.add2 (twist P a) (P.val.smul2 b.val T)
def TwistLaw := ∀ a b t : F P,rightMix P a b (twist P t)=twist P (a+b*t)
theorem leftLaw (a b s : F P) : leftMix P a b (source P s)=source P (a+b*s) := by
  rw [leftMix,AttributePairingCipher.scalar]
  let C := P.val.curve
  have hv := valid P
  letI : Fact C.p.Prime := ⟨hv.1⟩
  change C.add (C.smul _ C.gen) (C.smul _ C.gen)=C.smul _ C.gen
  rw [CurveOrder.scalar_gen C hv,CurveOrder.scalar_gen C hv,CurveOrder.scalar_gen C hv,CurveModel.raw_add C hv.2.1]
  apply congrArg (CurveModel.raw C)
  rw [←add_nsmul]
  apply (nsmul_eq_nsmul_iff_modEq ..).mpr
  rw [CurveOrder.order C hv]
  change (a.val+(b*s).val)%P.val.q=(a+b*s).val%P.val.q
  simp [ZMod.val_add]
def encrypt (pk : Public I) (w : Basis (F P)) (g : F P) (x y : I → F P) : QuadraticPairingFE.Cipher I :=
  ⟨source P g,
    fun i => (leftMix P (w.d*x i/det P w) (-w.c*g/det P w) (pk.s i),
      leftMix P (-w.b*x i/det P w) (w.a*g/det P w) (pk.s i)),
    fun j => (rightMix P (w.a*y j) (-w.b) (pk.t j),rightMix P (w.c*y j) (-w.d) (pk.t j))⟩
theorem reference (tw : TwistLaw P) (s t : I → F P) (w : Basis (F P)) (g : F P) (x y : I → F P) :
    encrypt P (publicKey P s t) w g x y=ciphertext P w g s t x y := by
  unfold TwistLaw at tw
  unfold encrypt publicKey ciphertext left right
  congr 1 <;> funext i <;> simp only [leftLaw,tw] <;> congr 2 <;> ring
theorem decoded (tw : TwistLaw P) (s t : I → F P) (w : Basis (F P)) (hw : det P w≠0)
    (g : F P) (x y : I → F P) (rows : List (I × I)) (f : I × I → F P)
    (values : List (F P)) (h : form P rows f x y ∈ values) :
    decode P values (decrypt P (encrypt P (publicKey P s t) w g x y) rows f (functionalKey P rows f s t)) =
      some (form P rows f x y) := by
  rw [reference P tw,correct P w hw]
  exact PairingFunctionalEvaluation.decoded P _ _ h
def augment (x : I → F P) : Option I → F P := fun i => i.elim 1 x
end Foundations.QuadraticPairingCipher
