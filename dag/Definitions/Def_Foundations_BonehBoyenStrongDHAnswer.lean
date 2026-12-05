import Definitions.Def_Foundations_BonehBoyenForgeryOutput
import Definitions.Def_Foundations_BonehBoyenExceptionalSchedule

/-! # Clocked q-SDH output on a fresh tag
The output machine receives the candidate tag, public inverse coefficient,
forged point, and public quotient point. Its tape computes the inverse-DH
point and returns the concatenation required by the original q-SDH game.
-/
namespace Foundations.BonehBoyen.StrongDHAnswer
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints

def sizes (P : CP) := (P.val.q.log2+1)::ForgeryOutput.sizes P
noncomputable def stage (P : CP) := ShamirRoot.seq
  (save (sizes P) (tuple [.reg 1,.reg 2,.reg 3]) (ForgeryOutput.circuit P))
  (route (CurvePoint.size P.val.curve::sizes P) (.cat (.reg 1) (.reg 0)))
def input (P : CP) (c v w d : F P) :=
  [P.val.curve.desc.encScalar c.val,PuncturedTape.word P v,P.val.g1 w.val,P.val.g1 d.val]

theorem run (P : CP) (c v w d : F P) :
    (stage P).M.run (encodeTuple (input P c v w d)) =
      PMF.pure (P.val.curve.desc.encScalar c.val ++ P.val.g1 (v*(w-d)).val) := by
  have len (x : F P) : (P.val.g1 x.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have hl : (input P c v w d).map List.length=sizes P := by
    simp [input,sizes,ForgeryOutput.sizes,PuncturedTape.word,DLog.GroupDesc.encScalar,
      DLog.ECParams.desc,DLog.bitsLE,Pairing.Params.q]
    exact ⟨len w,len d⟩
  have h := save_run _ (tuple [.reg 1,.reg 2,.reg 3]) _ _ _ hl
    (show (ForgeryOutput.circuit P).M.run _=PMF.pure (P.val.g1 (v*(w-d)).val) by
      simpa [eval_tuple,eval,input] using (ForgeryOutput.clock P v w d).2)
  rw [stage,followed _ _ _ _ h,route_run _ _ _ (by simp [hl,len])]
  rfl

def forgedTape (P : CP) (a c w blind : F P) (us : List (F P)) :=
  let cs := ExceptionalSchedule.coefficients us
  encodeTuple (input P c (blind*evalPoly (-c) cs)⁻¹ w (blind*quotientEval a (-c) cs))

theorem accepted (P : CP) (hq : 3<P.val.q) (a c w blind : F P) (us : List (F P))
    (nonzero : blind≠0) (fresh : c∉us) (verified : w*(a+c)=blind*ExceptionalSchedule.value us a) :
    (stage P).M.cost≤(stage P).bound ∧
    ((stage P).M.run (forgedTape P a c w blind us)).support ⊆ SearchWrapper.sdhOK P.val a.val := by
  refine ⟨(stage P).cost,?_⟩
  intro ans ha
  rw [forgedTape,run,PMF.mem_support_pure_iff] at ha
  subst ans
  let cs := ExceptionalSchedule.coefficients us
  have hn : evalPoly (-c) cs≠0 := by
    intro h
    exact fresh (by simpa using (ExceptionalSchedule.zero_iff us (-c)).mp ((ExceptionalSchedule.eval_roots us (-c)).symm.trans h))
  have prod := mul_ne_zero nonzero hn
  have h : (w-blind*quotientEval a (-c) cs)*(a+c)=blind*evalPoly (-c) cs := by
    have hv : w*(a+c)=blind*evalPoly a cs := by simpa only [cs,ExceptionalSchedule.eval_roots] using verified
    linear_combination hv + blind*ForgeryOutput.quotient_difference a (-c) cs
  have ac : a+c≠0 := fun he => prod (by simpa [he] using h.symm)
  have hi : (blind*evalPoly (-c) cs)⁻¹*(w-blind*quotientEval a (-c) cs)=(a+c)⁻¹ := by
    rw [←one_div (a+c)]
    apply (eq_div_iff ac).mpr
    rw [mul_assoc,h,inv_mul_cancel₀ prod]
  have hp : (a.val+c.val)%P.val.q=(a+c).val := (ZMod.val_add ..).symm
  have hne : (a+c).val≠0 := fun eq => ac (by rw [←ZMod.natCast_zmod_val (a+c),eq];simp)
  let C : DLog.ECParams := {P.val.curve with p:=P.val.q}
  letI : Fact C.p.Prime := prime P
  have inv := CurveModel.cast_inv C hq (a+c).val
  change ((DLog.powMod (a+c).val (P.val.q-2) P.val.q : ℕ) : F P)=((a+c).val : F P)⁻¹ at inv
  simp only [ZMod.natCast_zmod_val] at inv
  have nat := congrArg ZMod.val inv
  rw [ZMod.val_natCast,DLog.powMod_eq,Nat.mod_mod] at nat
  refine ⟨c.val,ZMod.val_lt c,hp ▸ hne,?_⟩
  change _ ++ P.val.g1 ((blind*evalPoly (-c) cs)⁻¹*(w-blind*quotientEval a (-c) cs)).val=_
  rw [hi,DLog.powMod_eq,Nat.pow_mod (a.val+c.val),hp,nat]
end Foundations.BonehBoyen.StrongDHAnswer
