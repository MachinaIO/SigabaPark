import Definitions.Def_Foundations_PolynomialDBDHCipher
import Definitions.Def_Foundations_AttributeDBDHReduction

/-! # Selective polynomial-feature FE on the encoded DBDH experiment
A challenge pair fixes the admissible functions. Clients may make adaptive
functional-key queries, with private coins, after receiving the ciphertext. -/
namespace Foundations.PolynomialDBDHGame
open Cslib Pairing PairingFunctionalEvaluation PolynomialDBDHCipher AttributeDBDHKeys AttributeDBDHWire
variable (P : Certified.Params) {I : Type} [Fintype I]
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
noncomputable local instance : DecidableEq I := Classical.decEq I
abbrev V := Vec (I:=I) P
abbrev Client := (I → Ext) → PolynomialDBDHCipher.Cipher I → ProbOracleComp (fun _ : V (I:=I) P => Option (F P)) Bool
noncomputable def seeds := Probability.PMF.uniformOfFintype (V (I:=I) P)
noncomputable def run (x y u : V (I:=I) P) (A : Client (I:=I) P) (pk : I → Ext) (ct : PolynomialDBDHCipher.Cipher I) : PMF Bool :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun f =>
    PMF.pure (if dot P f x=dot P f y then some (dot P f u) else none))) (A pk ct)
theorem sameKeys (x y u : V (I:=I) P) (α : F P) (A : Client (I:=I) P) (pk : I → Ext) (ct : PolynomialDBDHCipher.Cipher I) :
    run P x y (mask P u α (difference P x y)) A pk ct=run P x y u A pk ct := by
  unfold run
  congr 2
  funext f
  by_cases h : dot P f x=dot P f y <;> simp [h,key_law P u x y f α]
noncomputable def sim (x y m : V (I:=I) P) (A : Client (I:=I) P) (U B Z : Ext) :=
  (seeds (I:=I) P).bind fun u => run P x y u A (publicSim P U u (difference P x y))
    (cipherSim P B Z u (difference P x y) m)
noncomputable def game (x y m : V (I:=I) P) (A : Client (I:=I) P) (b : F P) :=
  (seeds (I:=I) P).bind fun s => run P x y s A (master P s) (enc P (master P s) m b)
theorem real (x y m : V (I:=I) P) (A : Client (I:=I) P) (α b : F P) :
    sim P x y m A (target P α) (target P b) (target P (α*b))=game P x y m A b := by
  let e := Equiv.addRight (fun i => α*difference P x y i)
  have he : (seeds (I:=I) P).map e=seeds P := Probability.PMF.uniformOfFintype_map_equiv _
  unfold game
  rw [←he,PMF.bind_map]
  unfold sim
  apply congrArg (PMF.bind _)
  funext u
  change _ = run P x y (mask P u α _) A (master P (mask P u α _)) (enc P (master P (mask P u α _)) m b)
  rw [sameKeys,public_law,real_cipher]
theorem ideal (x y : V (I:=I) P) (A : Client (I:=I) P) (α b : F P) :
    (uniform P).bind (fun z => sim P x y x A (target P α) (target P b) (target P z)) =
    (uniform P).bind (fun z => sim P x y y A (target P α) (target P b) (target P z)) := by
  let e := Equiv.subRight (1 : F P)
  have he : (uniform P).map e=uniform P := Probability.PMF.uniformOfFintype_map_equiv _
  conv_rhs => rw [←he,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  unfold sim
  apply congrArg (PMF.bind _)
  funext u
  exact congrArg (run P x y u A _) (shifted P b z u x y)
noncomputable def reader (x y m : V (I:=I) P) (A : Client (I:=I) P) (w : W) :=
  let v := unpack P w
  sim P x y m A (P.val.pair v.a v.c) (P.val.pair v.b (twist P 1)) v.z
theorem real_word_law (x y m : V (I:=I) P) (A : Client (I:=I) P) :
    ((bdhSample P.val).map (fun (w,z) => w++z)).bind (reader P x y m A)=
    (uniform P).bind (game P x y m A) := by
  unfold bdhSample reader
  have mult (a b c : F P) : a.val*b.val*c.val %P.val.q=(a*b*c).val := by simp [ZMod.val_mul,Nat.mod_mul_mod]
  have swap (a b c : F P) : a*b*c=a*c*b := by ring
  simp only [AttributeDBDHReduction.scalars,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,mult,unpack_law,pair,mul_one]
  simp_rw [show ∀ a b c : F P, sim P x y m A (target P (a*c)) (target P b) (target P (a*b*c))=game P x y m A b from
    fun a b c => (congrArg (fun t => sim P x y m A _ _ (target P t)) (swap a b c)).trans (real P x y m A _ _)]
  simp only [PMF.bind_const]
theorem ideal_word_law (x y : V (I:=I) P) (A : Client (I:=I) P) :
    (dbdhIdeal P.val).bind (reader P x y x A)=(dbdhIdeal P.val).bind (reader P x y y A) := by
  unfold dbdhIdeal reader
  simp only [AttributeDBDHReduction.scalars,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,unpack_law,pair,mul_one]
  apply congrArg (PMF.bind (uniform P)); funext a
  apply congrArg (PMF.bind (uniform P)); funext b
  apply congrArg (PMF.bind (uniform P)); funext c
  exact ideal P x y A _ _
end Foundations.PolynomialDBDHGame
