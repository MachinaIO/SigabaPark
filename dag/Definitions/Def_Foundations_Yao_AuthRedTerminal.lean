import Definitions.Def_Foundations_Yao_AuthRedQueue

/-! On an installed snapshot the terminal program recovers and routes the
output wires, constructs the exact authenticity queue, and evaluates it. -/
namespace Foundations.Yao.AuthRedTerminal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib PrepRowLaw

abbrev W := List Bool
def wire (p : Params) (f : Circuit) (i : ℕ) : Fin (nW p) :=
  ⟨outW f i % nW p,Nat.mod_lt _ (by unfold nW;omega)⟩
theorem wire_val (p : Params) (f : Circuit) (hf : IsCircuit p f) (i : ℕ) (hi : i < p.outputs) :
    (wire p f i).val = outW f i := by
  have h : i < f.outs.length := hf.2.2.1 ▸ hi
  exact Nat.mod_eq_of_lt (hf.2.2.2 _ (by simp [outW,List.getElem?_eq_getElem h]))

noncomputable def entry (p : Params) (ι κ j : ℕ) (f : Circuit) (x : W) (ρ : Rand p κ) (Y : W) (i : ℕ) :
    AuthRedScan.Entry κ :=
  (data ι κ j (AuthRedRecover.seed p κ ρ) (val f x) (wire p f i),tokAt p Y i)

theorem queue_law (p : Params) (k κ ι j N : ℕ) (f : Circuit) (x : W) (ρ : Rand p κ) (Y ref : W)
    (hf : IsCircuit p f) (hn : p.outputs ≤ N) :
    let rs := PrepBank.records p ι κ j (AuthRedRecover.seed p κ ρ) (val f x)
    let arg := encodeTuple [Turing.MultiTapeTM.frame (encodeTuple (f.outs.map fun w => rs.getD w [])),encodeTuple [Y,ref]]
    arg.length ≤ N →
    (AuthRedQueue.machine (PRF.paramsWord (prfParams k κ ι)) (zStar p ι) κ p.outputs N).run arg =
      PMF.pure (AuthRedBatch.queue p k κ ι j f x ρ Y ref) := by
  intro rs arg hN
  let e := entry p ι κ j f x ρ Y
  let ids := List.range p.outputs
  let es := ids.map e
  have recs : es.map AuthRedScan.record = f.outs.map (fun w => rs.getD w []) := by
    apply List.ext_getElem
    · simp [es,ids,hf.2.2.1]
    · intro i h₁ h₂
      have hi : i < p.outputs := by simpa [es,ids] using h₁
      have hj : i < f.outs.length := by simpa using h₂
      have hh := get_record ι κ j (AuthRedRecover.seed p κ ρ) (val f x) (wire p f i)
      rw [wire_val p f hf i hi] at hh
      simpa [es,ids,e,entry,AuthRedScan.record,rs,outW,List.getElem?_eq_getElem hj] using hh.symm
  have ep : AuthRedQueue.packet es Y ref = arg := by simp [AuthRedQueue.packet,recs,arg]
  have h := AuthRedQueue.run_machine p (PRF.paramsWord (prfParams k κ ι)) (zStar p ι) κ N es Y ref
    (by simp [es,ids,e,entry,AuthRedScan.token,AuthRedNormalize.tokens,List.map_map,Function.comp_def])
    (by simp [es,ids]) (ep ▸ hN) hn
  rw [ep] at h
  apply h.trans
  have el (i : ℕ) (hi : i ∈ ids) : AuthRedScan.eligible (e i) = AuthRedBatch.eligible p κ j f Y i := by
    simp [AuthRedScan.eligible,AuthRedRow.eligible,AuthRedBatch.eligible,AuthRedBatch.candidate,e,entry,data,
      wire_val p f hf i (List.mem_range.mp hi),Bool.decide_and]
  have ofl (i : ℕ) (hi : i ∈ ids) : AuthRedScan.off (e i) = AuthRedBatch.off p j f x ρ Y i := by
    change (!decide ((wire p f i).val=j) && decide ((tokAt p Y i).tail =
      (data ι κ j (AuthRedRecover.seed p κ ρ) (val f x) (wire p f i)).key (!(val f x (wire p f i))))) = _
    rw [AuthRedRecover.inactive,wire_val p f hf i (List.mem_range.mp hi)]
    simp [AuthRedBatch.off,AuthRedBatch.candidate];rfl
  have he : es.map AuthRedScan.eligible = ids.map (AuthRedBatch.eligible p κ j f Y) := by
    rw [show es = ids.map e from rfl,List.map_map];exact List.map_congr_left el
  have ho : es.any AuthRedScan.off = ids.any (AuthRedBatch.off p j f x ρ Y) := by
    simp only [es,List.any_map,Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨i,hi,hh⟩ <;> exact ⟨i,hi,by simpa [Function.comp_apply,ofl i hi] using hh⟩
  simp [AuthRedBatch.queue,he,ho,es,ids,e,entry,List.map_map,AuthRedScan.job,AuthRedRow.request,
    AuthRedBatch.request,AuthRedBatch.candidate,Function.comp_def];rfl

noncomputable def machine (p : Params) (k κ ι j N : ℕ) (M : Machine) :=
  let a := AuthRedRecover.machine p κ j N
  let b := AuthRedRoute.machine p κ a.time
  let c := AuthRedQueue.machine (PRF.paramsWord (prfParams k κ ι)) (zStar p ι) κ p.outputs (b.time+p.outputs)
  a.andThenLin (b.andThenLin (c.andThenLin (AuthRedBatch.machine p.outputs k κ ι M)))

theorem law {p : Params} {k κ ι : ℕ} {G : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) G F) (j N : ℕ) (h : W → W) (Y x : W) (f : Circuit) (ρ : Rand p κ)
    (hf : IsCircuit p f) (hx : IsInput p x) (hy : Y.length ≤ N) :
    let ref := (h (zStar p ι)).take ((G.machine PRF.Alg.eval).time+1)
    (AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref).length ≤ N →
    (machine p k κ ι j N (G.machine PRF.Alg.eval)).run
        (encodeTuple [Y,AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref]) =
      PMF.pure (AuthRedInline.last p ι κ F j h Y (some (f,x,ρ))) := by
  intro ref hb
  let a := AuthRedRecover.machine p κ j N
  let b := AuthRedRoute.machine p κ a.time
  let seed := AuthRedRecover.seed p κ ρ
  let rs := PrepBank.records p ι κ j seed (val f x)
  let aux := encodeTuple [Y,ref]
  have ha := AuthRedRecover.run_machine p ι κ j N Y ref x f ρ hf hx hy hb
  have hl := MLoop.length_le_time_of_mem_run a _ (encodeTuple [encCircuit f,aux,encodeTuple rs])
    (by rw [show a = _ from rfl,ha];simp [aux,rs,seed])
  have he := AuthRedRoute.run_machine p ι κ j a.time f aux seed (val f x) hf hl
  let arg := encodeTuple [Turing.MultiTapeTM.frame (encodeTuple (f.outs.map (fun w => rs.getD w []))),aux]
  have hb' := MLoop.length_le_time_of_mem_run b _ arg (by rw [show b = _ from rfl,he];simp [arg,aux,rs])
  have hq := queue_law p k κ ι j (b.time+p.outputs) f x ρ Y ref hf (by omega) (hb'.trans (Nat.le_add_right ..))
  rw [machine,Machine.run_andThenLin,ha,PMF.pure_bind,Machine.run_andThenLin,he,PMF.pure_bind,Machine.run_andThenLin,hq,PMF.pure_bind]
  exact AuthRedBatch.run_machine hc p j f x ρ Y h

end Foundations.Yao.AuthRedTerminal
