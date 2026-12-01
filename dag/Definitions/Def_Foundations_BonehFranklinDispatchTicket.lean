import Definitions.Def_Foundations_BonehFranklinStoppedDispatch
import Definitions.Def_Foundations_BonehFranklinNativeGap

/-! The stopped controller starts from a single DBDH challenge word and
draws its own bounded index. Domination holds after averaging the actual
real or independent native ticket, including the distribution of the index. -/
namespace Foundations.BonehFranklin.DispatchTicket
open SigabaNeo Cslib IndexedSimulator StoppedDispatch
open ROM (Word)
open scoped ENNReal
noncomputable def consume (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (idx t : ℕ) (w : Word) :=
  match TicketExperiment.parse w with
  | some d => A.runWith (StoppedDispatch.ports P p C d idx t b) (encodeTuple [IBE.paramsWord p,d.masterTwist]) (pack P {})
  | none => PMF.pure ([],pack P {stopped:=true})
noncomputable def game (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (t : ℕ) (fake : Bool) :=
  (BLSBoundedSampler.boundedFin (A.time+1) t).bind fun i =>
    (BonehBoyen.DBDHWrapper.game P.val fake).bind (consume P p C b A i.val t)
theorem mass (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (t : ℕ) (fake : Bool) :
    BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^(A.time+1))
      ((TicketExperiment.game P p C b A fake).map (Prod.map id (pack P))) (game P p C b A t fake) := by
  have one {α γ : Type} (D : PMF α) (S T : α → PMF γ) (r : ℝ≥0∞) (h : ∀ i,BLSOnlineLoss.Dominates r (S i) (T i)) :
      BLSOnlineLoss.Dominates r (D.bind S) (D.bind T) := by
    simpa only [one_mul] using BLSOnlineLoss.bind (BLSOnlineLoss.same 1 le_rfl D) h
  unfold TicketExperiment.game game
  rw [PMF.map_bind,pow_succ,mul_comm]
  apply BLSOnlineLoss.bind (BLSBoundedReduction.fin (A.time+1) t)
  intro i
  rw [PMF.map_bind]
  unfold BonehBoyen.DBDHWrapper.game
  simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,BLSReference.scalar_law P,
    PMF.bind_bind,PMF.bind_map,Function.comp_def,PMF.pure_bind]
  apply one;intro a
  apply one;intro β
  apply one;intro ρ
  have localHit (z : Fin P.val.q) :
      BLSOnlineLoss.Dominates ((BLSBoundedReduction.keep t)^A.time)
        ((TicketExperiment.consume P p C b A i.val (encodeTuple (BonehBoyen.DBDHWrapper.fields P.val a.val β.val ρ.val z.val))).map (Prod.map id (pack P)))
        (consume P p C b A i.val t (encodeTuple (BonehBoyen.DBDHWrapper.fields P.val a.val β.val ρ.val z.val))) := by
    simpa only [TicketExperiment.consume,consume,TicketExperiment.parsed] using StoppedDispatch.adaptive P p C a β ρ z i.val t b A
  cases fake
  · simp only [Bool.false_eq_true,ite_false,PMF.pure_bind]
    exact localHit ⟨_,Nat.mod_lt _ (Pairing.Params.primes_of_check P.property.1).2.pos⟩
  · simp only [ite_true,BLSReference.scalar_law P,PMF.bind_bind,PMF.bind_map,Function.comp_apply,PMF.pure_bind]
    exact one _ _ _ _ localHit

def hits (x : Word × Registers) := x.2.stopped=false ∧ NativeGap.target (x.1,x.2.native)
theorem accepted (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (t : ℕ) (fake : Bool) :
    ((BLSBoundedReduction.keep t)^(A.time+1)).toReal*NativeGap.dh P p C A b fake ≤ prob (game P p C b A t fake) hits := by
  classical
  have h := BLSOnlineLoss.map (mass P p C b A t fake) (fun z => decide (hits z))
  have v := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h true)
  rw [ENNReal.toReal_mul] at v
  simp only [PMF.map_comp,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply] at v
  have e₁ : ((fun z => decide (hits z)) ∘ Prod.map id (pack P)) ⁻¹' {true} = {z | NativeGap.hit z} := by
    ext z;change decide (NativeGap.hit z)=true ↔ NativeGap.hit z;exact decide_eq_true_iff
  have e₂ : (fun z => decide (hits z)) ⁻¹' {true} = {z | hits z} := by ext;simp
  rw [e₁,e₂] at v;exact v
end Foundations.BonehFranklin.DispatchTicket
