import Definitions.Def_Foundations_FSHVZKForward
import Definitions.Def_Foundations_Cascade_PacketChain

/-! # Native prepare and resume packets for the selected ROM HVZK transaction
The head reads the public label, forwards the untouched request and saves the
label and serialized table. The reply gate classifies an empty external response
before invoking the total transcript decoder and programming the recovered table. -/
namespace Foundations.FSHVZKPivotTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib ROM GlueP ElGamalM
open Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter FSCacheTape FSHVZKPackets
def B (n : ℕ) := 8*(n+1)
def emit (n : ℕ) := tuple [field n 2,tuple [lit [true],field n 4,field n 1]]
def code (n : ℕ) : Prog 42 := .prim (.copy 8 2) ⨾ rdN 3 8 39 (n+1) ⨾ rdN 4 8 39 (n+1) ⨾ (emit n).code 0
theorem flags (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,lf_rdN ..,(emit n).lf _⟩,EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_rdN ..) (EtMR.cf_seq2 (cf_rdN ..) ((emit n).cf _)))⟩
noncomputable def head (n : ℕ) := parseM [1,2] (code n) (n+1) (B n)
def job (w : ROM.Word) (s : ROM.State) := transcript w (FSHVZKForward.label w) s
theorem prepare (n : ℕ) (w : ROM.Word) (s : ROM.State) (hw : w.length≤n) (hs : (wire s.table).length≤n) :
    (head n).run (encodeTuple [wire s.table,w])=PMF.pure (encodeTuple [w,FSHVZKResume.save (job w s)]) := by
  rw [head,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> omega) (by simp [B,encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [code,run_seq,run_prim]
  have H := HashSignS.length_dropFrame_le w
  rw [HashSignS.run_rdN_gen (o:=3) (x:=8) (d:=39) (by decide) (by decide) (by decide) _ _ rfl
    (by change w.length<n+1;omega)]
  rw [HashSignS.run_rdN_gen (o:=4) (x:=8) (d:=39) (by decide) (by decide) (by decide) _ _ rfl
    (by change (dropFrame w).length<n+1;omega)]
  rw [(emit n).run_code _ _ (by simp [ld,updApp,Function.update_apply,Prim.apply])]
  have hl := (FSTripleNormalize.head_le (dropFrame w)).trans (H.trans hw)
  simp (config:={decide:=true}) [emit,job,transcript,FSHVZKResume.save,FSHVZKForward.label,
    value_tuple,lit,field,slice,put,env,port,Prim.apply,ld,updApp,Function.update_apply,Yao.QueryBytes.enc_zero,
    List.take_of_length_le hw,List.take_of_length_le hs,List.take_of_length_le hl]
def gateW (n : ℕ) := blank 1 (tuple [lit [],lit [false],lit [],field n 4])
  (tuple [field n 1,lit [true],field n 3,field n 4])
noncomputable def gate (n : ℕ) := route (B n) [1,2,3,4] (gateW n)
def choice (w a : ROM.Word) (s : ROM.State) := if a=[] then localJob [] s else job w s
theorem dispatch (n : ℕ) (w a : ROM.Word) (s : ROM.State) (hw : w.length≤n) (ha : a.length≤n) (ht : (wire s.table).length≤n) :
    (gate n).M.run (frame a++FSHVZKResume.save (job w s))=PMF.pure (frame a++FSHVZKResume.save (choice w a s)) := by
  have hl : (FSHVZKForward.label w).length≤n := (FSTripleNormalize.head_le _).trans ((HashSignS.length_dropFrame_le _).trans hw)
  change (gate n).M.run (encodeTuple [a,[true],FSHVZKForward.label w,wire s.table])=_
  rw [gate,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [B,encodeTuple_cons,encodeTuple_nil];omega)]
  by_cases e : a=[] <;>
    simp (config:={decide:=true}) [gateW,blank,value_tuple,field,slice,lit,ld,updApp,env,port,Function.update_apply,
      choice,e,FSHVZKResume.save,job,localJob,transcript,List.take_of_length_le ha,List.take_of_length_le ht,
      List.take_of_length_le hl,encodeTuple_cons,encodeTuple_nil]
noncomputable def tail (n : ℕ) := (gate n).M.andThenLin (FSHVZKResume.machine n)
theorem resume (n : ℕ) (w a : ROM.Word) (s : ROM.State) (hw : w.length≤n) (ha : a.length≤n) (ht : (wire s.table).length≤n) :
    (tail n).run (frame a++FSHVZKResume.save (job w s))=
      PMF.pure (encodeTuple [(FSHVZKForward.finish w s a).1,wire (FSHVZKForward.finish w s a).2.table]) := by
  have hl : (FSHVZKForward.label w).length≤n := (FSTripleNormalize.head_le _).trans ((HashSignS.length_dropFrame_le _).trans hw)
  rw [tail,Machine.run_andThenLin,dispatch n w a s hw ha ht,PMF.pure_bind,FSHVZKResume.law _ _ _ ha
    (by by_cases e : a=[] <;> simp [choice,e,localJob,job,transcript,hl])
    (by by_cases e : a=[] <;> simpa [choice,e,localJob,job,transcript] using ht)]
  by_cases e : a=[] <;> simp [choice,e,localJob,job,transcript,FSHVZKPackets.resume,FSHVZKForward.finish,FiatShamirROMComputational.post]
end Foundations.FSHVZKPivotTape
