import Definitions.Def_Foundations_IDSessionEngine
/-! # Stateful interpretation of the two-machine request handler
Input is the original query and persistent state. Both directions use the
native tape frame encoding, with an explicit limit on external answer bits.
-/
namespace Foundations.IDSessionHandler
open SigabaNeo SigabaNeo.Tape Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDContinuationTapes (W)
noncomputable def machine {ops : ℕ} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) :=
  let B := IDSessionEngine.width D P T S lim
  fwdF (IDSessionEngine.phase M D P hd hp op T B lim) (IDSessionEngine.clock D P T B lim)
noncomputable def serve {ops : ℕ} {τ : Type} (P : Machine) (op : Fin ops) (lim : ℕ) (q st : W) (req : Option W)
    (O : Fin ops × W → StateT τ PMF W) (t : τ) : PMF ((W × W) × τ) :=
  let after := fun r => (P.run (IDContinuationRun.packed q st r)).map (fun w => (IDReturnFrames.response w,IDReturnFrames.saved w))
  match req with
  | none => (after []).map (fun a => (a,t))
  | some w => (O (op,w) t).bind fun n => (after (n.1.take lim)).map (fun a => (a,n.2))
theorem runs {ops : ℕ} {τ : Type} (M D P : Machine) (hd : D.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (req : Option W) (dec : D.run (encodeTuple [q,st])=PMF.pure (IDRequestRoute.optionWord req))
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (machine M D P hd hp op T S lim) (Inline.layout q [] st)
      (fun t => (serve P op lim q st req O t).map fun a => (Inline.layout q a.1.1 a.1.2,a.2)) := by
  let B := IDSessionEngine.width D P T S lim
  let draw := PKE.HybridRelay.drawLocal D (encodeTuple [q,st])
  let use := IDContinuationPort.law M P op lim q st req
  have h := fwdRuns_of_sruns O _ _ (P:=fun v => v=G M q (lv [] st))
    (F:=fun _ => ProbOracleComp.sample draw >>= fun _ => use)
    (by rintro _ rfl;exact IDSessionEngine.execute M D P hd hp op T S lim q st hq hs req dec) _ rfl
  have sampled : ProbComp.eval draw=PMF.pure (IDRequestRoute.optionWord req) := dec
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,sampled,PMF.pure_map,PMF.pure_bind] at h
  cases req <;> simpa only [machine,use,serve,IDContinuationPort.law,IDContinuationRun.law,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,ProbOracleComp.runWith_bind,
    Machine.run,PKE.HybridRelay.drawLocal,PMF.map_comp,PMF.map_bind,Function.comp_def,Prod.map,id,layout_G] using h
end Foundations.IDSessionHandler
