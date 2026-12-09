import Definitions.Def_Foundations_IDSessionHandler
/-! # Random decisions in a physical request handler
The dispatcher accepts a mixture of canonical forwarding decisions, including
the empty local branch. This law applies even before a valid key is loaded. -/
namespace Foundations.IDRawDecision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase IDSessionEngine
open IDContinuationTapes (W)
def decode (w : W) : Option W := if w=[] then none else some (MultiTapeTM.unframe w)
theorem roundtrip (v : Option W) : decode (IDRequestRoute.optionWord v)=v := by
  cases v with
  | none => rfl
  | some w =>
    have nonempty : MultiTapeTM.frame w≠[] := by simp [MultiTapeTM.frame]
    simp [decode,IDRequestRoute.optionWord,encodeTuple_cons,encodeTuple_nil,nonempty]
theorem execute {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes) (op : Fin ops)
    (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (valid : ∀ w∈(D.run (encodeTuple [q,st])).support,∃ req,w=IDRequestRoute.optionWord req) :
    let B := width D P T S lim
    let draw := PKE.HybridRelay.drawLocal D (encodeTuple [q,st])
    At (phase M D P hd hp op T B lim) (clock D P T B lim) (G M q (lv [] st))
      (ProbOracleComp.sample draw >>= fun w => IDContinuationPort.law M P op lim q st (decode w)) := by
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
  let cont := fun z : Store (nT M) => IDContinuationPort.law (ops:=ops) M P op lim q st (decode (z (eW M 41)))
  have branch (w : W) (hw : w∈(ProbComp.eval draw).support) :
      At ((view ops M IDDispatchCall.copyPort).seq (IDContinuationPort.phase M P hp op B lim))
        (timeBoundT IDDispatchCall.copyPort (fun _ => B)+IDContinuationPort.clock P B lim)
        (G M q (Function.update u 41 w)) (cont (G M q (Function.update u 41 w))) := by
    have support : w∈(D.run (encodeTuple [q,st])).support := hw
    have wlim := length_le_time_of_mem D _ w support
    obtain ⟨req,rfl⟩ := valid w support
    let answer := IDRequestRoute.optionWord req
    simp only [cont,G_eW,Function.update_self,roundtrip]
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
  simpa only [cont,G_eW,Function.update_self] using thenSample draw (fun w => G M q (Function.update u 41 w)) cont localD branch
end Foundations.IDRawDecision
