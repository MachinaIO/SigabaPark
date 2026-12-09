import Definitions.Def_Foundations_IDWholeRelay
/-! # Randomized signature verification before a live decryption call
The continuation is selected by the verifier's sampled output. Rejected
requests make zero calls, including for probabilistic verification. -/
namespace Foundations.SigncryptionRandomPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDContinuationTapes (W)
open IDSessionEngine (phase clock width)
theorem execute {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes) (op : Fin ops)
    (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (read : W → Option W) (dec : ∀ w∈(D.run (encodeTuple [q,st])).support,w=IDRequestRoute.optionWord (read w)) :
    let B := width D P T S lim
    let draw := PKE.HybridRelay.drawLocal D (encodeTuple [q,st])
    At (phase M D P hd hp op T B lim) (clock D P T B lim) (G M q (lv [] st))
      (ProbOracleComp.sample draw >>= fun w => IDContinuationPort.law M P op lim q st (read w)) := by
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
  let cont := fun z : Store (nT M) => IDContinuationPort.law M P op lim q st (read (z (eW M 41)))
  have tail := thenSample draw (fun w => G M q (Function.update u 41 w)) cont localD
    (m':=(view ops M IDDispatchCall.copyPort).seq (IDContinuationPort.phase M P hp op B lim))
    (t':=timeBoundT IDDispatchCall.copyPort (fun _=>B)+IDContinuationPort.clock P B lim) (by
    intro w hw
    have support : w∈(D.run (encodeTuple [q,st])).support := hw
    have wlim := length_le_time_of_mem D _ w support
    let req := read w
    let answer := IDRequestRoute.optionWord req
    have canonical : w=answer:=dec w support
    simp only [cont,G_eW,Function.update_self]
    change At _ _ (G M q (Function.update u 41 w)) (IDContinuationPort.law M P op lim q st req)
    rw [canonical]
    rw [canonical] at wlim
    change (IDRequestRoute.optionWord req).length≤D.time at wlim
    have sq : (encodeTuple [q,st]).length≤B := by rw [GGMRoutine.len_pair];omega
    have fit : Fits u (fun _ => B) := fits_upd (fits_lv (by simp) (by simp)) 40 sq
    have cp := at_view ops M IDDispatchCall.copyPort (by trivial) (by rfl) B q _
      (fits_upd fit 41 (show answer.length≤B by unfold answer;omega))
    have load : IDDispatchCall.copyPort.run (Function.update u 41 answer)=IDDispatchCall.loaded u req := by
      simp [IDDispatchCall.copyPort,run_prim,Prim.apply,IDDispatchCall.loaded,answer]
    rw [load] at cp
    apply thenPure cp
    apply IDContinuationPort.execute _ _ _ _ _ _ _ _ _ sq (by omega) _ (by omega) _ (by omega)
    · cases e : req with
      | none => simp [IDOptionalPort.port]
      | some w =>
        rw [e] at wlim
        change (encodeTuple [w]).length≤D.time at wlim
        simp only [IDOptionalPort.port,List.length_append,List.length_replicate,Prog.length_frame]
        simp [encodeTuple_cons,encodeTuple_nil] at wlim
        omega
    · intro r hr
      simp only [IDContinuationRun.packed,GGMRoutine.len_pair]
      omega)
  simpa only [cont,G_eW,Function.update_self] using tail

theorem physical {ops : ℕ} {τ : Type} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (read : W → Option W) (dec : ∀ w∈(D.run (encodeTuple [q,st])).support,w=IDRequestRoute.optionWord (read w))
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (IDSessionHandler.machine M D P hd hp op T S lim) (Inline.layout q [] st)
      (fun t => ((D.run (encodeTuple [q,st])).bind fun w =>
        IDSessionHandler.serve P op lim q st (read w) O t).map fun a => (Inline.layout q a.1.1 a.1.2,a.2)) := by
  let d:=PKE.HybridRelay.drawLocal D (encodeTuple [q,st])
  have h:=fwdRuns_of_sruns O _ _ (P:=fun v=>v=G M q (lv [] st))
    (F:=fun _=>ProbOracleComp.sample d >>= fun w => IDContinuationPort.law M P op lim q st (read w))
    (by rintro _ rfl; exact execute M D P hd hp op T S lim q st hq hs read dec) _ rfl
  rw [layout_G]
  convert h using 1 <;> try rfl
  funext t
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro w _
  cases hr : read w <;> simp [IDSessionHandler.serve,IDContinuationPort.law,hr,IDContinuationRun.law,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,ProbOracleComp.runWith_bind,
    Machine.run,PKE.HybridRelay.drawLocal,PMF.map_comp,PMF.map_bind,Function.comp_def,Prod.map,id,layout_G]
end Foundations.SigncryptionRandomPort
