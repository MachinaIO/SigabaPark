import Definitions.Def_Foundations_FSAdaptiveSimService
import Definitions.Def_Foundations_FSStatementSimulator

/-! # Checked adaptive ROM proof port driven by one local conversation
The tape duplicates the request, installs a generated transcript with the
saved statement and table, and restores the table on rejection. The local
conversation law needs to hold only on genuine proof requests. The same
port handles honest-programmed and simulated transcript distributions. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
namespace Foundations.FSAdaptiveConversationPort
open SigabaNeo Cslib ROM SigmaProtocol Turing MultiTapeTM SigabaNeo.Tape.Prog
open GlueP ElGamalM Yao.PrepWriter Cascade.PacketRoute FiatShamirROMProgramming FiatShamirROMComputational
open FSHVZKPackets
def flatten (n : ℕ) := cat (framed (field n 1)) (field n 2)
def B (n : ℕ) := 100*(n+1)
noncomputable def beginM (T : Machine) (n : ℕ) := (FSHVZKPivotTape.head n).andThenLin (Carry.onFirst T (B n))
noncomputable def endM (n : ℕ) := (route (B n) [1,2] (flatten (B n))).M.andThenLin (FSHVZKPivotTape.tail n)
noncomputable def localM (T : Machine) (n : ℕ) := (beginM T n).andThenLin (endM n)
def save (w : ROM.Word) (s : ROM.State) := FSHVZKResume.save (FSHVZKPivotTape.job w s)
private theorem save_size (w : ROM.Word) (s : ROM.State) (n : ℕ) (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n) :
    (save w s).length≤6*n+8 := by
  have lab := (FSTripleNormalize.head_le (dropFrame w)).trans ((HashSignS.length_dropFrame_le w).trans hw)
  simp [save,FSHVZKPivotTape.job,FSHVZKResume.save,FSHVZKForward.label,transcript,encodeTuple_cons,encodeTuple_nil];omega
private theorem begin_run (T : Machine) (n : ℕ) (w : ROM.Word) (s : ROM.State) (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n) :
    (beginM T n).run (encodeTuple [FSCacheTape.wire s.table,w])=(T.run w).map (fun a => encodeTuple [a,save w s]) := by
  have size := save_size w s n hw ht
  rw [beginM,Machine.run_andThenLin,FSHVZKPivotTape.prepare n w s hw ht,PMF.pure_bind]
  change (Carry.onFirst T (B n)).run (frame w++encodeTuple [save w s])=_
  exact Carry.run_onFirst T _ _ _ (by simp [B,encodeTuple_cons,encodeTuple_nil];omega)
private theorem flatten_run (N : ℕ) (a saved : ROM.Word) (fit : (encodeTuple [a,saved]).length≤N) :
    (route N [1,2] (flatten N)).M.run (encodeTuple [a,saved])=PMF.pure (frame a++saved) := by
  have ha := (field_len [a,saved] a (by simp)).trans fit
  have hs := (field_len [a,saved] saved (by simp)).trans fit
  rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  simp (config:={decide:=true}) [flatten,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le ha,List.take_of_length_le hs]
private theorem end_run (n : ℕ) (w a : ROM.Word) (s : ROM.State) (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n)
    (ha : a.length≤n) : (endM n).run (encodeTuple [a,save w s])=PMF.pure (FSAdaptiveSimService.output (FSHVZKForward.finish w s a)) := by
  have size := save_size w s n hw ht
  rw [endM,Machine.run_andThenLin,flatten_run _ _ _ (by simp [B,encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_bind]
  exact FSHVZKPivotTape.resume n w a s hw ha ht
theorem process (T : Machine) (n : ℕ) (w : ROM.Word) (s : ROM.State)
    (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n) (clock : T.time≤n) :
    (localM T n).run (encodeTuple [FSCacheTape.wire s.table,w])=
      (T.run w).map (fun a => FSAdaptiveSimService.output (FSHVZKForward.finish w s a)) := by
  rw [localM,Machine.run_andThenLin,begin_run T n w s hw ht,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  exact end_run n w a s hw ht ((MLoop.length_le_time_of_mem_run T w a ha).trans clock)

noncomputable def flip (n : ℕ) := route (B n) [1,2] (tuple [field n 2,field n 1])
noncomputable def procedure (T : Machine) (n : ℕ) := (flip n).M.andThenLin (localM T n)
theorem input_order (T : Machine) (n : ℕ) (w tab : ROM.Word) (hw : w.length≤n) (ht : tab.length≤n) :
    (procedure T n).run (encodeTuple [w,tab])=(localM T n).run (encodeTuple [tab,w]) := by
  rw [procedure,Machine.run_andThenLin,flip,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [B,encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_bind]
  simp (config:={decide:=true}) [value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le hw,List.take_of_length_le ht]
private theorem decoded {X : Type} (f : X ↪ ROM.Word) (w : ROM.Word) (x : X) (hit : decodeBy f w=some x) : f x=w := by
  unfold decodeBy at hit
  split at hit
  · rename_i h;exact Option.some.inj hit ▸ Classical.choose_spec h
  · contradiction
theorem fields (R : Relation) (w : ROM.Word) (x : R.X) (y : R.Y) (hit : request R w=some (x,y)) :
    w=encodeTuple [R.encX x,R.encY y] := by
  simp only [request,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,can,hit⟩ := hit
  split at hit
  · simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨u,hu,v,hv,hit⟩ := hit
    split at hit
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      simpa [decoded _ _ _ hu,decoded _ _ _ hv] using (EtM.decodeArgs_some can).2.symm
    · contradiction
  · contradiction
noncomputable def conv (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (b : Bool) (x : R.X) (y : R.Y) := (uniformWord p.chalLen).bind fun c =>
  (if b then simulate p I y c else honestGiven p I x y c).map fun a => encodeTuple [a.1,c,a.2]
theorem law (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (early : Bool) (C T : Machine) (n : ℕ) (w : ROM.Word) (s : ROM.State)
    (valid : C.run w=PMF.pure [(request R w).isSome]) (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n)
    (clock : T.time≤n) (source : ∀ x y,request R w=some (x,y) → T.run w=conv R p I early x y) :
    (FSAdaptiveSimService.machine C (procedure T n) (n+(procedure T n).time)).run (encodeTuple [w,FSCacheTape.wire s.table])=
      (FSAdaptiveHybrid.kernel R p I h early (0,w) s).map FSAdaptiveSimService.output := by
  apply FSAdaptiveSimService.law _ _ _ _ _ _ _ _ _ _ valid (by omega) (by omega) (by omega)
  intro x y xy
  rw [input_order _ _ _ _ hw ht,process T n w s hw ht clock,source x y xy,conv,PMF.map_bind]
  have label : FSHVZKForward.label w=R.encY y := by rw [fields R w x y xy];simp [FSHVZKForward.label,encodeTuple_cons]
  have ok (t c z : ROM.Word) : encodeTuple [t,c,z]≠[] := by simp [encodeTuple_cons,frame]
  cases early <;> simp [simulated,programmed_transcript,PMF.map_bind,PMF.map_comp,Function.comp_def,
    FSHVZKForward.finish,ok,label,post_encode]
def statement (n : ℕ) := tuple [lit [],field n 2]
noncomputable def sample (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (Y n : ℕ) :=
  (route n [1,2] (statement n)).M.andThenLin (FSStatementSimulator.sample I (SigmaProtocol.paramsWord R p) Y p.chalLen)
theorem simulated_port (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
    (C : Machine) (Y n : ℕ) (w : ROM.Word) (s : ROM.State)
    (fixed : ∀ y : R.Y,(R.encY y).length=Y) (valid : C.run w=PMF.pure [(request R w).isSome])
    (hw : w.length≤n) (ht : (FSCacheTape.wire s.table).length≤n) :
    let T := sample R p I Y n
    let N := n+T.time
    (FSAdaptiveSimService.machine C (procedure T N) (N+(procedure T N).time)).run (encodeTuple [w,FSCacheTape.wire s.table])=
      (FSAdaptiveHybrid.kernel R p I h true (0,w) s).map FSAdaptiveSimService.output := by
  intro T N
  apply law _ _ _ _ _ _ _ _ _ _ valid (by unfold N;omega) (by unfold N;omega) (by unfold N;omega)
  intro x y xy
  have e := fields R w x y xy
  have bounded : (encodeTuple [R.encX x,R.encY y]).length≤n := e ▸ hw
  have yfit := (field_len [R.encX x,R.encY y] (R.encY y) (by simp)).trans bounded
  have prep : (route n [1,2] (statement n)).M.run w=PMF.pure (encodeTuple [[],R.encY y]) := by
    rw [e,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl bounded]
    simp (config:={decide:=true}) [statement,value_tuple,lit,field,slice,env,port,ld,updApp,Function.update_apply,List.take_of_length_le yfit]
  rw [show T=sample R p I Y n from rfl,sample,Machine.run_andThenLin,prep,PMF.pure_bind,←fixed y,FSStatementSimulator.transcript]
  rfl
end Foundations.FSAdaptiveConversationPort
