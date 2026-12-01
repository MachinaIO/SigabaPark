import Definitions.Def_Foundations_AttributeDBDHWire
/-! # Linear FE in the pairing target and fixed-degree monomial lifting
The public encryptor emits a target-group header and one target element
per feature. Including all quadratic monomials uses quadratic space. -/
namespace Foundations.PolynomialDBDHCipher
open Cslib Pairing PairingFunctionalEvaluation
variable (P : Certified.Params) {I : Type} [Fintype I]
abbrev Vec := I → F P
def dot (f x : Vec (I:=I) P) := ∑ i,f i*x i
def master (s : Vec (I:=I) P) := fun i => target P (s i)
structure Cipher (I : Type) where
  header : Ext
  entries : I → Ext
def enc (pk : I → Ext) (x : Vec (I:=I) P) (b : F P) : Cipher I :=
  ⟨target P b,fun i => P.val.mul (target P (x i)) (P.val.pow (pk i) b.val)⟩
def out (v : Cipher I) (f : Vec (I:=I) P) (k : F P) (rows : List I) :=
  weighted P rows (P.val.pow v.header (-k).val) f v.entries
theorem decrypts (rows : List I) (perm : rows.Perm (Finset.univ : Finset I).val.toList)
    (s x f : Vec (I:=I) P) (b : F P) :
    out P (enc P (master P s) x b) f (dot P f s) rows = target P (dot P f x) := by
  classical
  have cell (i : I) : (enc P (master P s) x b).entries i = target P (x i+s i*b) := by simp [enc,master,scale,plus]
  unfold out
  rw [show (enc P (master P s) x b).header=target P b from rfl,scale,
    weighted_eval P rows _ _ _ _ (fun i _ => cell i)]
  apply congrArg (target P)
  rw [(perm.map _).sum_eq]
  simp only [dot,Multiset.sum_map_toList]
  change b * -(∑ i,f i*s i) + (∑ i,(x i+s i*b)*f i) = ∑ i,f i*x i
  simp only [add_mul,Finset.sum_add_distrib]
  have h (i : I) : s i*b*f i=b*(f i*s i) := by ring
  simp_rw [h,mul_comm (x _) (f _)]
  rw [←Finset.mul_sum]
  ring
def difference (x y : Vec (I:=I) P) := fun i => y i-x i
def mask (v : Vec (I:=I) P) (α : F P) (d : Vec (I:=I) P) := fun i => v i+α*d i
theorem key_law (u x y f : Vec (I:=I) P) (α : F P) (legal : dot P f x=dot P f y) :
    dot P f (mask P u α (difference P x y))=dot P f u := by
  unfold dot at *
  simp only [mask,difference,mul_add,Finset.sum_add_distrib]
  have h (i : I) : f i*(α*(y i-x i))=α*(f i*y i-f i*x i) := by ring
  simp_rw [h]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,legal,sub_self,mul_zero,add_zero]
def publicSim (A : Ext) (u d : Vec (I:=I) P) := fun i =>
  P.val.mul (target P (u i)) (P.val.pow A (d i).val)
def cipherSim (B Z : Ext) (u d x : Vec (I:=I) P) : Cipher I :=
  ⟨B,fun i => P.val.mul (P.val.mul (target P (x i)) (P.val.pow B (u i).val)) (P.val.pow Z (d i).val)⟩
theorem public_law (α : F P) (u d : Vec (I:=I) P) :
    publicSim P (target P α) u d=master P (mask P u α d) := by funext i;simp [publicSim,master,mask,scale,plus]
theorem real_cipher (α b : F P) (u d x : Vec (I:=I) P) :
    cipherSim P (target P b) (target P (α*b)) u d x=enc P (master P (mask P u α d)) x b := by
  unfold cipherSim enc
  apply congrArg (Cipher.mk _)
  funext i
  simp only [master,mask,scale,plus]
  congr 1
  ring
theorem shifted (b z : F P) (u x y : Vec (I:=I) P) :
    cipherSim P (target P b) (target P z) u (difference P x y) x =
    cipherSim P (target P b) (target P (z-1)) u (difference P x y) y := by
  unfold cipherSim
  apply congrArg (Cipher.mk _)
  funext i
  simp only [scale,plus,difference]
  congr 1
  ring
end Foundations.PolynomialDBDHCipher
