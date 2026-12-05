import Definitions.Def_Foundations_FSTripleNormalize
import Definitions.Def_Foundations_FSOnePortClient
import Definitions.Def_Foundations_FSCacheTape
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! # Concrete adaptive HVZK transcript resume tape in the ROM
The verifier response is normalized using the total triple decoder. The selected
branch emits the proof and prepends the programmed entry to the persistent table.
An ordinary call restores its saved reply and table, for every challenger output. -/
namespace Foundations.FSHVZKResume
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GlueP ElGamalM GGMHM
open Cascade.PacketRoute Yao.PrepWriter FSHVZKPackets FSCacheTape
def width (n : ℕ) := 32*(n+1)
def save (j : Job) := encodeTuple [[j.2.1],j.2.2.1,wire j.2.2.2.table]
def writer (B : ℕ) := test 2 0
  (tuple [tuple [field B 5,field B 7],cat (framed (tuple [tuple [field B 3,field B 5],lit [false],field B 6])) (field B 4)])
  (tuple [field B 3,field B 4])
def body (B : ℕ) : Prog 42 := rdL 1 39 B [5,6,7] ⨾ (writer B).code 0
noncomputable def tail (n : ℕ) := parseM [1,2,3,4] (body (width n)) (width n) (width n)
noncomputable def machine (n : ℕ) := (Carry.onFirst (FSTripleNormalize.machine n) (width n)).andThenLin (tail n)
theorem shape (B : ℕ) : (body B).LoopFree ∧ (body B).CoinFree :=
  ⟨⟨lf_rdL ..,(writer B).lf _⟩,EtMR.cf_seq2 (cf_rdL ..) ((writer B).cf _)⟩
theorem triple (w : ROM.Word) : ∃ t c z : ROM.Word,decodeTuple 3 w=[t,c,z] ∧
    t.length≤w.length ∧ c.length≤w.length ∧ z.length≤w.length := by
  classical
  by_cases valid : ∃ xs : List ROM.Word,xs.length=3 ∧ encodeTuple xs=w
  · obtain ⟨xs,l,rfl⟩ := valid
    obtain ⟨t,c,z,rfl⟩ := List.length_eq_three.mp l
    exact ⟨t,c,z,decodeTuple_encodeTuple [t,c,z],field_len _ _ (by simp),field_len _ _ (by simp),field_len _ _ (by simp)⟩
  · exact ⟨[],[],[],by simp [decodeTuple,valid,List.replicate_succ]⟩
theorem law (n : ℕ) (j : Job) (a : ROM.Word) (ha : a.length≤n) (hs : j.2.2.1.length≤n)
    (ht : (wire j.2.2.2.table).length≤n) :
    (machine n).run (MultiTapeTM.frame a++save j)=PMF.pure (encodeTuple [(resume j a).1,wire (resume j a).2.table]) := by
  obtain ⟨call,b,label,s⟩ := j
  obtain ⟨t,c,z,eq,lt,lc,lz⟩ := triple a
  change label.length≤n at hs
  change (wire s.table).length≤n at ht
  rw [machine,Machine.run_andThenLin,Carry.run_onFirst _ _ a _ (by
    simp [save,width,encodeTuple_cons,encodeTuple_nil];omega),FSTripleNormalize.law _ _ ha,PMF.pure_map,PMF.pure_bind,eq]
  change (tail n).run (encodeTuple [encodeTuple [t,c,z],[b],label,wire s.table])=_
  rw [tail,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl <;> simp [width,encodeTuple_cons,encodeTuple_nil] <;> omega)
    (by simp [width,encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [body,run_seq]
  rw [run_rdL (x:=1) (d:=39) (by decide) (width n) [5,6,7] [t,c,z] [] _ rfl (by decide) (by decide)
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> unfold width <;> omega) (by simp [ld,updApp]) rfl]
  rw [(writer (width n)).run_code _ _ (by simp [ld,updApp,Function.update_apply])]
  have l (w : ROM.Word) (hw : w.length≤n) : w.take (width n)=w := List.take_of_length_le (by unfold width;omega)
  cases b <;> simp (config:={decide:=true}) [writer,test,value_tuple,field,slice,cat,lit,framed,put,env,port,
    ld,updApp,Function.update_apply,Yao.QueryBytes.enc_zero,hd,l _ hs,l _ ht,l _ (lt.trans ha),l _ (lc.trans ha),l _ (lz.trans ha),
    resume,FiatShamirROMComputational.post,eq,FiatShamirROMProgramming.result,FiatShamirROMProgramming.coordinate,
    record,program,wire,tagged,GGM.encE,encodeTuple_cons,encodeTuple_nil] at * <;> rw [List.take_of_length_le (l _ ht)]
end Foundations.FSHVZKResume
