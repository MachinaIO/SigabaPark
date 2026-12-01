import Definitions.Def_Foundations_AttributeDBDHKeys
/-! # Public view of the asymmetric DBDH selective-attribute reduction
Only the challenge labels receive components. Master public parameters and
ciphertext components use the three asymmetric source powers supplied by the
pairing DBDH challenge. -/
namespace Foundations.AttributeDBDHView
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys
variable (P : Certified.Params) {I : Type}
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
def pub (S : I → Bool) (r : I → F P) (A : BasePoint) (C : TwistPoint) : Public I :=
  ⟨fun i => if S i then source P (r i) else P.val.curve.smul (r i).val A,P.val.pair A C⟩
def challenge (S : I → Bool) (r : I → F P) (B : BasePoint) (z m : Ext) : AttributePairingCipher.Cipher I :=
  ⟨fun i => if S i then some (P.val.curve.smul (r i).val B) else none,P.val.mul m z⟩
theorem public_law (S : I → Bool) (r : I → F P) (a c : F P) :
    pub P S r (source P a) (twist P c)=publicKey P (exponent P S r a) (a*c) := by
  unfold pub publicKey
  apply congrArg₂ _
  · funext i
    cases h : S i <;> simp [h,exponent,AttributePairingCipher.scalar,mul_comm]
  · exact pair P _ _
theorem real_cipher (S : I → Bool) (r : I → F P) (a b c : F P) (m : Ext) :
    challenge P S r (source P b) (target P (a*b*c)) m =
      encrypt P (publicKey P (exponent P S r a) (a*c)) S b m := by
  unfold challenge encrypt publicKey
  apply congrArg₂ _
  · funext i
    cases h : S i <;> simp [h,exponent,AttributePairingCipher.scalar,mul_comm]
  · rw [scale]
    congr 2 <;> ring
theorem hidden (S : I → Bool) (r : I → F P) (B : BasePoint) (x y : F P) :
    (uniform P).map (fun z => challenge P S r B (target P z) (target P x)) =
      (uniform P).map (fun z => challenge P S r B (target P z) (target P y)) := by
  have dist : (uniform P).map (Equiv.addLeft (x-y))=uniform P := Probability.PMF.uniformOfFintype_map_equiv _
  conv_rhs => rw [←dist,PMF.map_comp]
  apply congrArg (fun f => (uniform P).map f)
  funext z
  change challenge P S r B (target P z) (target P x)=challenge P S r B (target P (x-y+z)) (target P y)
  unfold challenge
  rw [plus,plus,show y+(x-y+z)=x+z by ring]
def setupEquiv (S : I → Bool) (a : (F P)ˣ) : ((I → (F P)ˣ) × F P) ≃ ((I → (F P)ˣ) × F P) where
  toFun v := (fun i => if S i then v.1 i else a*v.1 i, (a:F P)*v.2)
  invFun v := (fun i => if S i then v.1 i else a⁻¹*v.1 i,(↑a⁻¹:F P)*v.2)
  left_inv := by
    rintro ⟨r,c⟩
    apply Prod.ext
    · funext i
      cases h : S i <;> simp [h,←mul_assoc]
    · change (↑a⁻¹ : F P)*((a:F P)*c)=c
      rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  right_inv := by
    rintro ⟨r,c⟩
    apply Prod.ext
    · funext i
      cases h : S i <;> simp [h,←mul_assoc]
    · change (a:F P)*((↑a⁻¹:F P)*c)=c
      rw [←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
theorem setup_distribution [Fintype I] [DecidableEq I] (S : I → Bool) (a : (F P)ˣ) :
    (Probability.PMF.uniformOfFintype ((I → (F P)ˣ) × F P)).map (setupEquiv P S a)=
      Probability.PMF.uniformOfFintype _ := Probability.PMF.uniformOfFintype_map_equiv _
end Foundations.AttributeDBDHView
