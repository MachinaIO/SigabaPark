import Definitions.Def_Foundations_BonehBoyenPowerCost

import Definitions.Def_Foundations_Cascade_PacketChain

/-! Prepare the entire programmed signing queue from one raw q-SDH ticket.
Every row has its own public quotient coefficients. A map loop reuses the
same point accumulator for all rows, preserving order and repeated tags. -/
namespace Foundations.BonehBoyen.SlotWorker
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints
attribute [local irreducible] PowerAccumulator.machine Machine.run GGMHM.idM Machine.andThenLin first routeN

def job (P : CP) (blind : F P) (us : List (F P)) (u : F P) :=
  tuple [PowerTicket.prep P (us.length-1) ((ExceptionalSchedule.coefficients (us.erase u)).map (blind*·)),
    .literal (PuncturedTape.word P u)]
noncomputable def worker (P : CP) (n cap : ℕ) := first cap (PowerAccumulator.machine P (n-1))
def row (P : CP) (a blind : F P) (us : List (F P)) (u : F P) :=
  encodeTuple [P.val.g1 (blind*ExceptionalSchedule.value us a/(a+u)).val,PuncturedTape.word P u]

theorem row_run (P : CP) (d : ℕ) (a blind u : F P) (us : List (F P)) (B : ℕ)
    (hu : u∈us) (cap : us.length≤d) (good : -a∉us)
    (fit : (eval id (SearchWrapper.fields P.val d a.val 0 true).flatten [] (job P blind us u)).length≤B) :
    (worker P us.length B).M.run (eval id (SearchWrapper.fields P.val d a.val 0 true).flatten [] (job P blind us u))=PMF.pure (row P a blind us u) := by
  let raw := (SearchWrapper.fields P.val d a.val 0 true).flatten
  let N := (SearchWrapper.lengths P.val d true).sum
  have len : raw.length=N := by dsimp [raw,N];rw [List.length_flatten,SearchWrapper.layout]
  let coeffs := fun u => (ExceptionalSchedule.coefficients (us.erase u)).map (blind*·)
  let arg := fun u => eval id raw [] (PowerTicket.prep P (us.length-1) (coeffs u))
  have packed : eval id raw [] (job P blind us u)=encodeTuple [arg u,PuncturedTape.word P u] := by
    simp [job,eval_tuple,eval,arg,coeffs]
  rw [show eval id (SearchWrapper.fields P.val d a.val 0 true).flatten [] (job P blind us u)=_ from packed] at fit ⊢
  have h := Cascade.PacketRoute.first_run B (PowerAccumulator.machine P (us.length-1)) (arg u) [PuncturedTape.word P u] fit
  have e := SigningSetup.slot P d a blind u us hu cap good
  dsimp only at e
  rw [PowerTicket.stage,List.length_erase_of_mem hu] at e
  have r := routing N [] (PowerTicket.prep P (us.length-1) (coeffs u)) raw len
  have start : (routeN N [] (PowerTicket.prep P (us.length-1) (coeffs u))).M.run raw=PMF.pure (arg u) := by simpa only [routeN,unpack,arg] using r
  have v := (followed _ (PowerAccumulator.machine P (us.length-1)) _ _ start).symm.trans e
  rw [v,PMF.pure_map] at h
  exact h

end Foundations.BonehBoyen.SlotWorker
