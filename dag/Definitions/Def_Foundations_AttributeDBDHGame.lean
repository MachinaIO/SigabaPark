import Definitions.Def_Foundations_AttributeDBDHView
import CslibFrontier.Languages.Probabilistic.Oracle

/-! # Adaptive functional-key queries for a selectively chosen attribute set
Messages can be chosen after setup and after any legal extraction queries.
The continuation receives its chosen-message challenge and may extract
further policy keys. The attribute set is fixed before setup. -/
namespace Foundations.AttributeDBDHGame
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys AttributeDBDHView
variable (P : Certified.Params) {I : Type}
abbrev Keys (I : Type) := fun _ : Policy I => Option (Key I)
abbrev Program (I X : Type) := ProbOracleComp (Keys I) X
structure Messages (P : Certified.Params) (I : Type) where
  left : F P
  right : F P
  afterCipher : AttributePairingCipher.Cipher I → Program I Bool
abbrev Adversary := Public I → Program I (Messages P I)
noncomputable def run {X : Type} (S : I → Bool) (issue : Policy I → PMF (Key I)) (client : Program I X) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun p =>
    if allows S p then PMF.pure none else (issue p).map some)) client
noncomputable def experiment (S : I → Bool) (pk : Public I) (issue : Policy I → PMF (Key I))
    (cipher : F P → AttributePairingCipher.Cipher I) (adv : Adversary (I:=I) P) (bit : Bool) : PMF Bool :=
  (run S issue (adv pk)).bind fun msg =>
    run S issue (msg.afterCipher (cipher (if bit then msg.right else msg.left)))
noncomputable def simulation (S : I → Bool) (r : I → F P) (A B : BasePoint) (A₂ C : TwistPoint)
    (z : Ext) (adv : Adversary (I:=I) P) (bit : Bool) :=
  experiment P S (pub P S r A C) (fun p => simulated P S r A₂ C p 1 0)
    (fun m => challenge P S r B z (target P m)) adv bit
theorem oracle_eq {X : Type} (S : I → Bool) (r : I → F P) (hr : ∀ i,r i≠0)
    (a c : F P) (ha : a≠0) (client : Program I X) :
    run S (fun p => simulated P S r (twist P a) (twist P c) p 1 0) client =
      run S (fun p => honest P (exponent P S r a) p (a*c)) client := by
  unfold run
  congr 2
  funext p
  cases h : allows S p
  · simp [h,keys P S r hr a c ha p 1 0 (by simp [h]),share]
  · simp [h]
theorem real_game (S : I → Bool) (r : I → F P) (hr : ∀ i,r i≠0) (a b c : F P) (ha : a≠0)
    (adv : Adversary (I:=I) P) (bit : Bool) :
    simulation P S r (source P a) (source P b) (twist P a) (twist P c) (target P (a*b*c)) adv bit =
      experiment P S (publicKey P (exponent P S r a) (a*c)) (fun p => honest P (exponent P S r a) p (a*c))
        (fun m => encrypt P (publicKey P (exponent P S r a) (a*c)) S b (target P m)) adv bit := by
  unfold simulation experiment
  simp only [public_law,oracle_eq P S r hr a c ha,real_cipher]
theorem ideal_game (S : I → Bool) (r : I → F P) (A B : BasePoint) (A₂ C : TwistPoint)
    (adv : Adversary (I:=I) P) :
    (uniform P).bind (fun z => simulation P S r A B A₂ C (target P z) adv false) =
    (uniform P).bind (fun z => simulation P S r A B A₂ C (target P z) adv true) := by
  unfold simulation experiment
  rw [PMF.bind_comm (uniform P),PMF.bind_comm (uniform P)]
  apply congrArg (PMF.bind _)
  funext m
  simp only [Bool.false_eq_true,ite_false,ite_true]
  have he := hidden P S r B m.left m.right
  have eq := congrArg (fun law => law.bind (fun ct =>
    run S (fun p => simulated P S r A₂ C p 1 0) (m.afterCipher ct))) he
  simpa only [PMF.bind_map,Function.comp_def] using eq
end Foundations.AttributeDBDHGame
