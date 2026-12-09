import Definitions.Def_Foundations_BonehBoyenSlotBatch
import Definitions.Def_Foundations_BonehBoyenCollisionScan

/-! Compute the public key and the whole programmed signing queue from
two copies of the same raw q-SDH ticket. The machine reads no witness. -/
namespace Foundations.BonehBoyen.ScheduleSetup
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires
open Cascade.PacketChain
attribute [local irreducible] SlotQueue.machine SigningSetup.stage carry Machine.run CollisionScan.flip routeN
def coefficients (P : CP) (b : F P) (us : List (F P)) := (ExceptionalSchedule.coefficients us).map (b*·)
noncomputable def copy (P : CP) (d : ℕ) := routeN (SearchWrapper.lengths P.val d true).sum [] (tuple [.input,.input])
noncomputable def rows (P : CP) (d : ℕ) (b : F P) (us : List (F P)) : Stage :=
  let M := SlotQueue.machine P d b us
  ⟨M,M.cost,le_rfl⟩
noncomputable def stage (P : CP) (d : ℕ) (b δ : F P) (us : List (F P)) (swap : Bool) (E : Evaluator P.val) :=
  carry (copy P d) (fun _ => SigningSetup.stage P d us.length true swap (coefficients P b us) δ E)
    (fun B => carry (CollisionScan.flip B) (fun _ => rows P d b us) CollisionScan.flip)

theorem run (P : CP) (d : ℕ) (a b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) (good : -a∉us) :
    (stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a)=PMF.pure (encodeTuple
      [SigningSetup.vk P true swap a δ (b*ExceptionalSchedule.value us a),
       encodeTuple (us.map (SlotWorker.row P a b us))]) := by
  let raw := SlotQueue.rawWord P d a
  let pk := SigningSetup.vk P true swap a δ (b*ExceptionalSchedule.value us a)
  let slots := encodeTuple (us.map (SlotWorker.row P a b us))
  have len : raw.length=(SearchWrapper.lengths P.val d true).sum := by
    dsimp only [raw,SlotQueue.rawWord];rw [List.length_flatten,SearchWrapper.layout]
  have c : (copy P d).M.run raw=PMF.pure (encodeTuple [raw,raw]) := by
    have h := routing _ [] (tuple [.input,.input]) _ len
    simpa only [copy,routeN,eval_tuple,List.map_cons,List.map_nil,eval] using h
  have scale (cs : List (F P)) : evalPoly a (cs.map (b*·))=b*evalPoly a cs := by
    induction cs with
    | nil => simp [evalPoly]
    | cons x xs ih => simp only [List.map_cons,evalPoly,ih];ring
  have key := SigningSetup.run P d us.length true swap a δ 0 (coefficients P b us) E cap
    (by simp [coefficients,PublicSchedule.coefficient_length])
  rw [coefficients,scale,ExceptionalSchedule.eval_roots] at key
  apply pure_carry _ _ _ raw raw pk [raw] c (fun _ => key)
  intro fit
  apply pure_carry _ _ _ _ raw slots [pk] (CollisionScan.flip_run _ pk raw fit)
    (fun _ => SlotBatch.run P d a b us cap good)
  exact CollisionScan.flip_run _ slots pk

open scoped ENNReal
theorem exceptional (P : CP) (d : ℕ) (b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) :
    (Probability.PMF.uniformOfFintype (F P)).toOuterMeasure
      {a | (stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a) ≠ PMF.pure (encodeTuple
        [SigningSetup.vk P true swap a δ (b*ExceptionalSchedule.value us a),
         encodeTuple (us.map (SlotWorker.row P a b us))])} ≤
      us.length*(P.val.q:ℝ≥0∞)⁻¹ := by
  have h := ExceptionalSchedule.exceptional us
  rw [ZMod.card] at h
  apply le_trans _ h
  apply (Probability.PMF.uniformOfFintype (F P)).toOuterMeasure.mono
  intro a fail
  have mem : -a∈us := by
    by_contra miss
    exact fail (run P d a b δ us swap E cap miss)
  change evalPoly a (ExceptionalSchedule.coefficients us)=0
  rw [ExceptionalSchedule.eval_roots]
  exact (ExceptionalSchedule.zero_iff us a).mpr mem
end Foundations.BonehBoyen.ScheduleSetup
