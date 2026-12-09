import Definitions.Def_Foundations_BonehBoyenChallengeCipher
import Definitions.Def_Foundations_BonehBoyenSelectPublic
import Definitions.Def_Foundations_BonehBoyenSelectiveKeyPort

/-! The product-KDF ticket supplies the two header words and candidate key.
A public-key stage, a sampled extraction stage and the installed decoded
cipher service all admitted requests. The controller enforces selection,
off-target extraction and the single equal-length message challenge. -/
namespace Foundations.BonehBoyen.SelectiveDispatch
open SigabaNeo Cslib PuncturedPoints
open scoped ENNReal
abbrev State (P : CP) := Option (F P × Bool)
noncomputable def ports (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y key : Word) (t : ℕ) (b : Bool) (q : Fin 3 × Word) (s : State P) : PMF (Word × State P) :=
  match s with
  | none =>
    if q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 then match decode q.2 with
      | some i => ((SelectPublic.stage P).M.run (encodeTuple (SelectPublic.input P i a κ w))).map fun pk => (pk,some (i,false))
      | none => PMF.pure ([],none)
    else PMF.pure ([],none)
  | some (i,used) =>
    if q.1=IBE.selKeyOp then match decode q.2 with
      | some j => if IBE.IsId p q.2 ∧ j≠i then
          (SelectiveKeyPort.physical P t (P.val.g1 a.val) (P.val.g1 (0:F P).val) i j κ w).map fun v => (v,s)
        else PMF.pure ([],s)
      | none => PMF.pure ([],s)
    else if q.1=IBE.selEncOp then match decodeArgs 2 q.2 with
      | some [m,n] => if !used ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
          ((ChallengeCipher.decoder (C.cipher.machine .enc)).M.run
            (encodeTuple [Cipher.paramsWord C.cp,key,if b then n else m])).map fun ct => (encodeTuple [x,y,ct],some (i,true))
        else PMF.pure ([],s)
      | _ => PMF.pure ([],s)
    else PMF.pure ([],s)

private theorem cipher_run (C : Selective.Components) (key m : Word) :
    (ChallengeCipher.decoder (C.cipher.machine .enc)).M.run (encodeTuple [Cipher.paramsWord C.cp,key,m])=
      Cipher.enc C.cp C.cipher key m := by
  rw [ChallengeCipher.decoder,GenericThresholdDec.Wires.decoded_run,Cipher.enc,out1,Impl.run,PMF.map_comp];rfl

theorem step (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y key : Word) (t : ℕ) (b : Bool) (q : Fin 3 × Word) (s : State P) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      (SelectiveKDF.responder P p C decode κ a w x y key b q s) (ports P p C decode κ a w x y key t b q s) := by
  have same (D : PMF (Word × State P)) := BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le t) D
  cases s with
  | none =>
    by_cases reg : q.1=IBE.selSelectOp ∧ IBE.IsId p q.2
    · cases h : decode q.2 <;> simp only [SelectiveKDF.responder,ports,ite_eq_left reg,h,SelectPublic.run,PMF.pure_map,SelectPublic.pk] <;> apply same
    · simp only [SelectiveKDF.responder,ports,ite_eq_right reg];apply same
  | some st =>
    rcases st with ⟨i,used⟩
    by_cases op : q.1=IBE.selKeyOp
    · simp only [SelectiveKDF.responder,ports,ite_eq_left op]
      cases dec : decode q.2 with
      | none => apply same
      | some j =>
        by_cases valid : IBE.IsId p q.2 ∧ j≠i
        · simp only [ite_eq_left valid]
          have h := BLSOnlineLoss.map (SelectiveKeyPort.mask P hq t a 0 i j κ w) (fun v : Word => (v,some (i,used)))
          simpa only [PMF.map_comp,Function.comp_def,SelectiveHybrid.keyAnswer,puncturedKey,
            ite_true,zero_mul,neg_zero,zero_div,zero_add,sub_zero] using h
        · simp only [ite_eq_right valid];apply same
    · simp only [SelectiveKDF.responder,ports,ite_eq_right op,cipher_run];apply same

theorem adaptive (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y key : Word) (t : ℕ) (b : Bool) (A : Machine 3) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      (A.runWith (SelectiveKDF.responder P p C decode κ a w x y key b) (IBE.paramsWord p) none)
      (A.runWith (ports P p C decode κ a w x y key t b) (IBE.paramsWord p) none) := by
  apply BLSOnlineLoss.interpret _ (BLSBoundedReduction.keep_le t) (Sum.elim (fun _ => 0) (fun _ => 1)) _ _ _
    (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time _).1
  rintro (n|q) s
  · exact BLSOnlineLoss.same _ (by simp) _
  · simpa only [Sum.elim_inr,pow_one,OracleComp.sumHandler] using step P hq p C decode κ a w x y key t b q s

noncomputable def draw (P : CP) (t : ℕ) := (BLSBoundedSampler.boundedFin P.val.q t).map (SelectiveKeyPort.residue P)
noncomputable def client (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ : F P) (b : Bool) (A : Machine 3) (x y key : Word) (t : ℕ) :=
  (draw P t).bind fun a => (draw P t).bind fun w =>
    A.runWith (ports P p C decode κ a w x y key t b) (IBE.paramsWord p) none

theorem setup (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ : F P) (b : Bool) (A : Machine 3) (x y key : Word) (t : ℕ) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^(A.time+2))
      (SelectiveKDF.client P p C decode κ b A x y key) (client P p C decode κ b A x y key t) := by
  have h := BLSOnlineLoss.map (BLSBoundedReduction.fin P.val.q t) (SelectiveKeyPort.residue P)
  rw [Probability.PMF.uniformOfFintype_map_equiv] at h
  have e := BLSOnlineLoss.bind h (fun a => BLSOnlineLoss.bind h (fun w => adaptive P hq p C decode κ a w x y key t b A))
  rw [show BLSBoundedReduction.keep t^(A.time+2)=BLSBoundedReduction.keep t*(BLSBoundedReduction.keep t*BLSBoundedReduction.keep t^A.time) by ring]
  exact e
end Foundations.BonehBoyen.SelectiveDispatch
