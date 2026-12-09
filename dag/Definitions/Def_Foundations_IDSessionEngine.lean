import Definitions.Def_Foundations_IDContinuationPort
/-! # The complete resumable request engine
A preprocessor runs on the actual source request and the saved state. A
nonempty decision frame produces exactly one external call. A second local
machine consumes the source packet and the reply and reinstalls both outputs.
-/
namespace Foundations.IDSessionEngine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDContinuationTapes (W)
noncomputable def phase {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T B lim : ℕ) :=
  (takePhase (Op:=Fin ops) T (eT M)).seq ((view ops M (GGMRoutine.stA B)).seq
    ((work ops M D hd).seq ((view ops M IDDispatchCall.copyPort).seq (IDContinuationPort.phase M P hp op B lim))))
def clock (D P : Machine) (T B lim : ℕ) := takeTime T+(timeBoundT (GGMRoutine.stA B) (fun _ => B)+
  (machTime D+(timeBoundT IDDispatchCall.copyPort (fun _ => B)+IDContinuationPort.clock P B lim)))
def width (D P : Machine) (T S lim : ℕ) := 12*(T+S+lim+D.time+P.time+1)
theorem execute {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes) (op : Fin ops)
    (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (req : Option W) (dec : D.run (encodeTuple [q,st])=PMF.pure (IDRequestRoute.optionWord req)) :
    let B := width D P T S lim
    let draw := PKE.HybridRelay.drawLocal D (encodeTuple [q,st])
    At (phase M D P hd hp op T B lim) (clock D P T B lim) (G M q (lv [] st))
      (ProbOracleComp.sample draw >>= fun _ => IDContinuationPort.law M P op lim q st req) := by
  intro B draw
  have Bval : B=12*(T+S+lim+D.time+P.time+1) := rfl
  have source := at_take ops M T q st
  rw [List.take_of_length_le (by omega : q.length ≤ T+1)] at source
  apply thenPure source
  have input := at_view ops M (GGMRoutine.stA B) (GGMRoutine.lf_stA _) (GGMRoutine.cf_stA _) B q _
    (fits_upd (fits_lv (a:=[]) (by simp) (show st.length≤B by omega)) 39 (by omega : q.length≤B))
  rw [GGMRoutine.run_stA _ _ _ (by omega) (by omega)] at input
  apply thenPure input
  let u := GGMRoutine.vA q st
  have localD := at_work ops M D hd q u (by simp [u,GGMRoutine.vA,lv])
  rw [show u 40=encodeTuple [q,st] by simp [u,GGMRoutine.vA]] at localD
  let answer := IDRequestRoute.optionWord req
  let cont := IDContinuationPort.law M P op lim q st req
  apply thenSample draw (fun w => G M q (Function.update u 41 w)) (fun _ => cont) localD
  intro w hw
  have support : w∈(D.run (encodeTuple [q,st])).support := hw
  have wlim := length_le_time_of_mem D _ w support
  rw [dec,PMF.mem_support_pure_iff] at support
  subst w
  have sq : (encodeTuple [q,st]).length≤B := by rw [GGMRoutine.len_pair];omega
  have fit : Fits u (fun _ => B) := fits_upd (fits_lv (by simp) (by simp)) 40 sq
  have cp := at_view ops M IDDispatchCall.copyPort (by trivial) (by rfl) B q _
    (fits_upd fit 41 (show answer.length≤B by unfold answer;omega))
  have load : IDDispatchCall.copyPort.run (Function.update u 41 answer)=IDDispatchCall.loaded u req := by
    simp [IDDispatchCall.copyPort,run_prim,Prim.apply,IDDispatchCall.loaded,answer]
  rw [load] at cp
  apply thenPure cp
  apply IDContinuationPort.execute _ _ _ _ _ _ _ _ _ sq (by omega) _ (by omega) _ (by omega)
  · cases req with
    | none => simp [IDOptionalPort.port]
    | some w =>
      change (encodeTuple [w]).length≤D.time at wlim
      simp only [IDOptionalPort.port,List.length_append,List.length_replicate,Prog.length_frame]
      simp [encodeTuple_cons,encodeTuple_nil] at wlim
      omega
  · intro r hr
    simp only [IDContinuationRun.packed,GGMRoutine.len_pair]
    omega
end Foundations.IDSessionEngine
