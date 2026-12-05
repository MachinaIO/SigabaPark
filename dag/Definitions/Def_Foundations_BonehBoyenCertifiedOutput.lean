import Definitions.Def_Foundations_BonehBoyenForgeryOutput
import Definitions.Def_Foundations_Pairing_Target
import Definitions.Def_Foundations_BLSPairingCalls

/-! # Certified d-CDH target from two pairing evaluations
Both second-source inputs are passed untouched to their pairing calls.
Negation and the correction for m^(d+2) take place in the source group.
One multiplication in the implemented target combines the evaluations.
-/
namespace Foundations.BonehBoyen.CertifiedOutput
open SigabaNeo Cslib Pairing PuncturedPoints
def gt (P : CP) (x : F P) := P.val.pow P.val.gtGen x.val
def twistPt (P : CP) (x : F P) := P.val.smul2 x.val P.val.gen2
def combineResult (P : CP) (U V : BasePoint) (top base : TwistPoint) :=
  P.val.encGT (P.val.mul (P.val.pair U top) (P.val.pair V base))

theorem eval_pair (P : CP) (x y : F P) :
    P.val.pair (pt P x) (twistPt P y)=gt P (x*y) := by
  have hp := P.property.2 (⟨x.val,ZMod.val_lt x⟩) (⟨y.val,ZMod.val_lt y⟩)
  change P.val.pair (pt P x) (twistPt P y)=P.val.pow P.val.gtGen (x.val*y.val) at hp
  rw [hp,gt]
  apply (Target.powers_eq_iff P.val P.property.1 ..).mpr
  simp [ZMod.val_mul]

theorem mul_gt (P : CP) (x y : F P) : P.val.mul (gt P x) (gt P y)=gt P (x+y) := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  have eq : P.val.mul (gt P x) (gt P y) = P.val.pow P.val.gtGen (x.val+y.val) := by
    apply Target.image_injective _ (Target.reduced_mul _ hp ..) (Target.reduced_pow _ hp ..)
    rw [Target.image_mul _ hp,gt,gt,Target.image_pow _ hp,Target.image_pow _ hp,Target.image_pow _ hp,pow_add]
  rw [eq,gt]
  apply (Target.powers_eq_iff _ P.property.1 ..).mpr
  simp [ZMod.val_add]

def negativeCorrection (P : CP) (m : F P) (d : ℕ) (inv tail : BasePoint) :=
  addMul P (-1) tail (addMul P (-(m^(d+2))) inv (pt P 0))

theorem dcdh (P : CP) (a m r w h : F P) (cs : List (F P)) (d : ℕ)
    (fresh : evalPoly m cs≠r) (verified : w*(a-m)+r=evalPoly a cs) :
    let u := (evalPoly m cs-r)⁻¹*(w-quotientEval a m cs)
    let inv := pt P u
    let corr := negativeCorrection P m d inv (pt P (powerTail a m d))
    combineResult P inv corr (twistPt P (h*a^(d+2))) (twistPt P h) =
      P.val.gt (h*a^(d+1)).val := by
  dsimp only
  have hi : (w-quotientEval a m cs)*(a-m)=evalPoly m cs-r := by
    linear_combination verified + ForgeryOutput.quotient_difference a m cs
  have hm : a-m≠0 := fun e => fresh (sub_eq_zero.mp (by simpa [e] using hi.symm))
  have inv : (evalPoly m cs-r)⁻¹*(w-quotientEval a m cs)=(a-m)⁻¹ := by
    rw [←one_div (a-m)]
    apply (eq_div_iff hm).mpr
    rw [mul_assoc,hi,inv_mul_cancel₀ (sub_ne_zero.mpr fresh)]
  have power : a^(d+2)-m^(d+2)=(a-m)*(a^(d+1)+powerTail a m d) := by
    induction d with
    | zero => simp [powerTail];ring
    | succ d ih => simp only [powerTail,pow_succ] at ih ⊢;linear_combination m*ih
  rw [inv,combineResult,negativeCorrection,action,action,eval_pair,eval_pair,mul_gt]
  change P.val.encGT (gt P _) = P.val.encGT (gt P _)
  apply congrArg (fun z => P.val.encGT (gt P z))
  field_simp [hm]
  linear_combination h*power

/-- If the forgery discloses the master exponent as its message, a single
source scalar multiplication followed by the supplied pairing already
solves d-CDH. This branch includes master-message nonce collisions. -/
theorem master (P : CP) (a h m : F P) (d : ℕ) (hit : a=m) :
    P.val.encGT (P.val.pair (pt P (m^(d+1))) (twistPt P h))=P.val.gt (h*a^(d+1)).val := by
  subst m;rw [eval_pair];simp only [gt,Params.gt,mul_comm]
end Foundations.BonehBoyen.CertifiedOutput
