import Definitions.Def_Foundations_BonehBoyenSampledKey
import Definitions.Def_Foundations_BLSBoundedReduction

/-! The adaptive selective DBDH simulation with the physical key-extraction
tape installed. Its inputs contain the two challenge points, identities and
public shifts. Bounds on complete transcripts include arbitrary repetitions,
invalid requests, and interleaving of extraction with the challenge. -/
namespace Foundations.BonehBoyen.SelectiveKeyPort
open SigabaNeo Cslib SelectiveHybrid PuncturedPoints
open scoped ENNReal
def residue (P : CP) : Fin P.val.q ≃ F P where
  toFun x := (x.val : F P)
  invFun z := ⟨z.val,z.val_lt⟩
  left_inv x := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])
  right_inv z := ZMod.natCast_zmod_val z
noncomputable def unframe (w : Word) := (decodeTuple 1 w).getD 0 []
noncomputable def physical (P : CP) (t : ℕ) (A B : Word) (i j κ δ : F P) :=
  ((SampledKey.stage P t).M.run (encodeTuple (SampledKey.input P i j κ δ A B))).map unframe
noncomputable def ports (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (b : Bool) (a β ρ : F P) (t : ℕ) (q : Fin 3 × Word) (s : State (F P)) :=
  let ordinary := handler (pairingEncoding P.val C decode) p true b a β ρ q s
  match s with
  | some (i,κ,δ,_) => if q.1=IBE.selKeyOp then match decode q.2 with
      | some j => if IBE.IsId p q.2 ∧ j≠i then
          (physical P t (P.val.g1 a.val) (P.val.g1 β.val) i j κ δ).map fun k => (k,s)
        else ordinary
      | none => ordinary
    else ordinary
  | none => ordinary

theorem mask (P : CP) (hq : 3<P.val.q) (t : ℕ) (a β i j κ δ : F P) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((Probability.PMF.uniformOfFintype (F P)).map fun u =>
        let z := keyAnswer true a β i κ δ j u
        encodeTuple [P.val.g1 z.1.val,P.val.g1 z.2.val])
      (physical P t (P.val.g1 a.val) (P.val.g1 β.val) i j κ δ) := by
  rw [physical,SampledKey.run P hq]
  rw [←Probability.PMF.uniformOfFintype_map_equiv (residue P),PMF.map_comp,PMF.map_comp]
  let f := fun u : Fin P.val.q =>
    let z := keyAnswer true a β i κ δ j (residue P u)
    encodeTuple [P.val.g1 z.1.val,P.val.g1 z.2.val]
  change BLSOnlineLoss.Dominates _ ((Probability.PMF.uniformOfFintype (Fin P.val.q)).map f)
    ((BLSBoundedSampler.boundedFin P.val.q t).map _)
  have eq (u : Fin P.val.q) :
      unframe (SampledKey.output P i j κ δ (u.val:F P) (pt P a) (pt P β))=f u := by
    simp only [SampledKey.output,PuncturedPoints.key_law,Prod.map_apply,unframe]
    rw [show ∀ w : Word, decodeTuple 1 (encodeTuple [w])=[w] from fun w => decodeTuple_encodeTuple [w]]
    rfl
  convert BLSOnlineLoss.map (BLSBoundedReduction.fin P.val.q t) f using 2
  exact funext eq

theorem step (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (b : Bool) (a β ρ : F P) (t : ℕ) (q : Fin 3 × Word) (s : State (F P)) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t) (handler (pairingEncoding P.val C decode) p true b a β ρ q s)
      (ports P p C decode b a β ρ t q s) := by
  cases s with
  | none => exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
  | some z =>
    rcases z with ⟨i,κ,δ,used⟩
    unfold ports
    by_cases key : q.1=IBE.selKeyOp
    · cases hj : decode q.2 with
      | none => simp only [key,ite_true,hj];exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
      | some j =>
        by_cases valid : IBE.IsId p q.2 ∧ j≠i
        · simp only [handler,pairingEncoding,key,ite_true,hj,valid]
          simp only [if_pos (show True ∧ j≠i from ⟨trivial,valid.2⟩)]
          simpa only [PMF.map_comp,Function.comp_def] using BLSOnlineLoss.map (mask P hq t a β i j κ δ) (fun k => (k,some (i,κ,δ,used)))
        · simp only [key,ite_true,hj,valid,ite_false];exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _
    · simp only [key,ite_false];exact BLSOnlineLoss.same _ (BLSBoundedReduction.keep_le _) _

theorem adaptive (P : CP) (hq : 3<P.val.q) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (b : Bool) (a β ρ : F P) (t : ℕ) (A : Machine 3) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      (A.runWith (handler (pairingEncoding P.val C decode) p false b a β ρ) (IBE.paramsWord p) none)
      ((A.runWith (ports P p C decode b a β ρ t) (IBE.paramsWord p) none).map (Prod.map id (project a β))) := by
  have h : BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
      (A.runWith (handler (pairingEncoding P.val C decode) p true b a β ρ) (IBE.paramsWord p) none)
      (A.runWith (ports P p C decode b a β ρ t) (IBE.paramsWord p) none) := by
    apply BLSOnlineLoss.interpret _ (BLSBoundedReduction.keep_le t) (Sum.elim (fun _ => 0) (fun _ => 1)) _ _ _
      (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time _).1
    rintro (n|q) s
    · exact BLSOnlineLoss.same _ (by simp) _
    · simpa only [Sum.elim_inr,pow_one,OracleComp.sumHandler] using step P hq p C decode b a β ρ t q s
  rw [←SelectiveHybrid.adaptive (pairingEncoding P.val C decode) p b a β ρ A]
  exact BLSOnlineLoss.map h _

end Foundations.BonehBoyen.SelectiveKeyPort
