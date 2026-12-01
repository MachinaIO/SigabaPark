import Definitions.Def_Foundations_AttributePairingFE
/-! # Public encryption and policy decryption of a target subgroup message
The attribute public key contains one source point per attribute and a
single target element. A decryption key contains only formula-labelled
twist points. -/
namespace Foundations.AttributePairingCipher
open Pairing PairingFunctionalEvaluation AttributePairingFE BLSArithmetic
variable (P : Certified.Params) {A : Type}
structure Public (A : Type) where
  key : A → BasePoint
  mask : Ext
def publicKey (t : A → F P) (y : F P) : Public A := ⟨fun a => source P (t a),target P y⟩
structure Cipher (A : Type) where
  components : A → Option BasePoint
  header : Ext
def encrypt (pk : Public A) (present : A → Bool) (s : F P) (message : Ext) : Cipher A :=
  ⟨fun a => if present a then some (P.val.curve.smul s.val (pk.key a)) else none,
   P.val.mul message (P.val.pow pk.mask s.val)⟩
def decrypt (key : Key A) (ct : Cipher A) :=
  (recover P ct.components key).map fun z => P.val.mul ct.header (P.val.pow z ((-1 : F P).val))
theorem scalar (x k : F P) : P.val.curve.smul k.val (source P x)=source P (k*x) := by
  rw [source,scalar_point]
  let C := P.val.curve
  have hv := valid P
  letI : Fact C.p.Prime := ⟨hv.1⟩
  change C.smul _ C.gen=C.smul _ C.gen
  rw [CurveOrder.scalar_gen C hv,CurveOrder.scalar_gen C hv]
  apply congrArg (CurveModel.raw C)
  apply (nsmul_eq_nsmul_iff_modEq ..).mpr
  rw [CurveOrder.order C hv]
  change k.val*x.val % P.val.q=(k*x).val % P.val.q
  simp [ZMod.val_mul]
theorem correct (t : A → F P) (ht : ∀ a,t a≠0) (coins : List Bool → F P)
    (y s m : F P) (present : A → Bool) (p : Policy A) :
    decrypt P (derive P t coins p [] y) (encrypt P (publicKey P t y) present s (target P m)) =
      if allows present p then some (target P m) else none := by
  have hc : (encrypt P (publicKey P t y) present s (target P m)).components = components P t present s := by
    funext a
    simp [encrypt,publicKey,components,scalar]
  rw [decrypt,hc,policy_law P t ht]
  cases h : allows present p <;> simp [h,encrypt,publicKey,scale,plus,mul_comm]
end Foundations.AttributePairingCipher
