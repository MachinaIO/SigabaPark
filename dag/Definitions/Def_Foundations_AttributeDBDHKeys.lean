import Definitions.Def_Foundations_PairingTwistLinear
import Definitions.Def_Foundations_AttributePairingCipher

/-! # Simulation of monotone key-policy keys under asymmetric DBDH
For the fixed challenge attribute set, a node carries an affine share
a*(k*c+u). A satisfying child must receive zero coefficient k. At an AND
gate a fresh uniform shift makes the left share uniform conditional on the
parent. OR gates copy the share. -/
namespace Foundations.AttributeDBDHKeys
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE QuadraticPairingCipher
variable (P : Certified.Params) {I : Type}
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
noncomputable def uniform := Probability.PMF.uniformOfFintype (F P)
noncomputable def honest (t : I → F P) : Policy I → F P → PMF (Key I)
  | .attr i, y => pure (.attr i (twist P (y/t i)))
  | .either l r, y => do return .either (←honest t l y) (←honest t r y)
  | .both l r, y => do
    let z ← uniform P
    return .both (←honest t l z) (←honest t r (y-z))
def exponent (S : I → Bool) (r : I → F P) (a : F P) (i : I) := if S i then r i else a*r i
def share (a c k u : F P) := a*(k*c+u)
noncomputable def simulated (S : I → Bool) (r : I → F P) (A C : TwistPoint) :
    Policy I → F P → F P → PMF (Key I)
  | .attr i,k,u => pure (.attr i (if S i then rightMix P 0 (u/r i) A else rightMix P (u/r i) (k/r i) C))
  | .either l h,k,u => do return .either (←simulated S r A C l k u) (←simulated S r A C h k u)
  | .both l h,k,u => do
    let z ← uniform P
    let kl := if allows S l then 0 else k
    return .both (←simulated S r A C l kl z) (←simulated S r A C h (k-kl) (u-z))
def rekey (a c k : F P) (ha : a≠0) : F P ≃ F P where
  toFun z := share P a c k z
  invFun y := y/a-k*c
  left_inv z := by dsimp [share];field_simp;ring
  right_inv y := by dsimp [share];field_simp;ring
theorem keys (S : I → Bool) (r : I → F P) (hr : ∀ i,r i≠0) (a c : F P) (ha : a≠0)
    (p : Policy I) (k u : F P) (permitted : allows S p=true → k=0) :
    simulated P S r (twist P a) (twist P c) p k u =
      honest P (exponent P S r a) p (share P a c k u) := by
  induction p generalizing k u with
  | attr i =>
    cases h : S i
    · simp only [simulated,h,Bool.false_eq_true,ite_false,PairingTwistLinear.law P _ _ _,honest,exponent]
      congr 3
      unfold share
      field_simp [ha,hr i]
      ring
    · have hk := permitted (by simpa [allows] using h)
      subst k
      simp [simulated,h,PairingTwistLinear.law P _ _ _,honest,exponent,share]
      congr 3
      ring
  | either l v il iv =>
    unfold simulated honest
    rw [il k u (fun h => permitted (by simp [allows,h])),iv k u (fun h => permitted (by simp [allows,h]))]
  | both l v il iv =>
    let kl : F P := if allows S l then 0 else k
    have hl : allows S l=true → kl=0 := by simp +contextual [kl]
    have hv : allows S v=true → k-kl=0 := by
      intro h
      cases e : allows S l
      · simp [kl,e]
      · have z := permitted (by simp [allows,e,h])
        simp [kl,e,z]
    have dist : (uniform P).map (rekey P a c kl ha)=uniform P := Probability.PMF.uniformOfFintype_map_equiv _
    unfold simulated honest
    change (uniform P).bind _ = (uniform P).bind _
    conv_rhs => rw [←dist,PMF.bind_map]
    apply congrArg (PMF.bind (uniform P))
    funext z
    have residual : share P a c (k-kl) (u-z)=share P a c k u - share P a c kl z := by unfold share;ring
    dsimp only [Function.comp_def]
    change _ = (honest P _ l (share P a c kl z)).bind _
    simp only [bind,il kl z hl,iv (k-kl) (u-z) hv,residual,kl,rekey]
    rfl
end Foundations.AttributeDBDHKeys
