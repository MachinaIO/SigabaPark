import Definitions.Def_Foundations_IDRawDecision
import Definitions.Def_Foundations_IDNativeOutput
import Definitions.Def_Foundations_IDNormalizedCost
/-! # Total interpretation of bounded machines deciding external requests
A closed sanitizer preserves canonical decisions on live requests. For every
other output it uses the first frame as the forwarded payload. The saved state
and the response each fit within the postprocessor's clock on every input. -/
namespace Foundations.IDRawPorts
open SigabaNeo SigabaNeo.Tape Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open IDHostCircuit IDRawDecision IDSessionHandler
noncomputable def sanitizer : Wire IDNativeOutput.raw :=
  let u := root IDNativeOutput.raw
  let z := literal IDNativeOutput.raw []
  IDMarkedDispatch.choose u z z (tupleW [u.atField 0])
theorem cleans (N : ℕ) (w : W) (fit : w.length≤N) :
    (sanitizer.gate N).M.run w=PMF.pure (IDRequestRoute.optionWord (decode w)) := by
  let d : IDNativeOutput.raw.D N := ⟨w,fit⟩
  apply (sanitizer.run N d).trans
  apply congrArg PMF.pure
  change (if w=[] then [] else (tupleW [_]).value N d)=_
  rw [tuple_value]
  by_cases e : w=[]
  · simp [e,decode,IDRequestRoute.optionWord]
  · simp [e,decode,IDRequestRoute.optionWord,value_at,nth,d,root,IDNativeOutput.raw]
noncomputable def clean (D : Machine) := D.andThenLin ((sanitizer.gate D.time).M)
theorem cleaned (D : Machine) (x : W) :
    (clean D).run x=(D.run x).map (fun w => IDRequestRoute.optionWord (decode w)) := by
  rw [clean,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  exact fun w hw => cleans _ w (length_le_time_of_mem D x w hw)
noncomputable def step {m : ℕ} {τ : Type} (D P : Machine) (port : Fin m) (lim : ℕ)
    (O : Fin m × W → StateT τ PMF W) (q s : W) (t : τ) :=
  (D.run (encodeTuple [q,s])).bind fun w =>
    (serve P port lim q s (decode w) O t).map fun a => (a.1.1,a.1.2,a.2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem withFilter {ops : ℕ} {τ : Type} (M Z D P : Machine)
    (filter : ∀ x,Z.run x=(D.run x).map (fun w => IDRequestRoute.optionWord (decode w))) (hd : Z.tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (IDSessionHandler.machine M Z P hd hp op T S lim) (Inline.layout q [] st)
      (fun t => (step D P op lim O q st t).map fun a => (Inline.layout q a.1 a.2.1,a.2.2)) := by
  let B := IDSessionEngine.width Z P T S lim
  let draw := PKE.HybridRelay.drawLocal Z (encodeTuple [q,st])
  let k := fun w : W => IDContinuationPort.law (ops:=ops) M P op lim q st (decode w)
  have good (w) (hw : w∈(Z.run (encodeTuple [q,st])).support) : ∃ req,w=IDRequestRoute.optionWord req := by
    rw [filter,PMF.mem_support_map_iff] at hw
    obtain ⟨v,_,rfl⟩ := hw;exact ⟨_,rfl⟩
  have H := fwdRuns_of_sruns O _ _ (P:=fun v => v=G M q (lv [] st))
    (F:=fun _ => ProbOracleComp.sample draw >>= k)
    (by rintro _ rfl;exact IDRawDecision.execute _ _ _ hd hp op T S lim q st hq hs good) _ rfl
  have eq (t : τ) : ProbOracleComp.runWith O (ProbOracleComp.sample draw >>= k) t =
      (step D P op lim O q st t).map (fun a => (Inline.layout q a.1 a.2.1,a.2.2)) := by
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,step,PMF.map_bind]
    change (Z.run _).bind _=_
    rw [filter,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext w
    simp only [Function.comp_apply,k,roundtrip]
    cases e : decode w <;> simp only [e,serve,IDContinuationPort.law,IDContinuationRun.law,
      ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_query,ProbOracleComp.runWith_bind,
      Machine.run,PKE.HybridRelay.drawLocal,PMF.map_comp,PMF.map_bind,Function.comp_def,Prod.map,id,layout_G]
  simp only [eq] at H
  rw [layout_G]
  exact H
theorem physical {ops : ℕ} {τ : Type} (M D P : Machine) (hd : (clean D).tapes≤M.tapes) (hp : P.tapes≤M.tapes)
    (op : Fin ops) (T S lim : ℕ) (q st : W) (hq : q.length≤T) (hs : st.length≤S)
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (IDSessionHandler.machine M (clean D) P hd hp op T S lim) (Inline.layout q [] st)
      (fun t => (step D P op lim O q st t).map fun a => (Inline.layout q a.1 a.2.1,a.2.2)) :=
  withFilter M (clean D) D P (cleaned D) hd hp op T S lim q st hq hs O
end Foundations.IDRawPorts
