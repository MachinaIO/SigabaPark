import Definitions.Def_Foundations_SigChallengeIDSessionInvariant

/-! # Unpacking and rebuilding the common session packet
The original external query and the prover live-bit vector survive verifier
journal operations. A separate private register records whether any attempt
was opened. All scratch registers are cleared on returning to the caller.
-/
namespace Foundations.SigChallengeIDJournalFrame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open SigChallengeIDControlPorts (W pack)
open MultiTapeTM (frame)
abbrev outer (q a st : W) : Store 12 := Inline.layout (m:=9) q a st
def word (phase spent : Bool) (vk saved rows live : W) := pack phase vk saved (frame (spent::rows)++live)
def staged (q a : W) (phase spent : Bool) (vk saved rows live : W) : Store 12 :=
  ld [0,1,2,6,7,8,10,11] [q,a,rows,[spent],vk,saved,live,[phase]]

def unpack (B : ℕ) : Prog 12 :=
  .prim (.snocHead 11 2) ⨾ .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ rdL 3 5 (B+1) [7,8,9] ⨾
    .prim (.copy 10 3) ⨾ .prim (.clear 3) ⨾ .prim (.snocHead 6 9) ⨾ .prim (.tail 9) ⨾
    .prim (.copy 2 9) ⨾ .prim (.clear 9)

theorem unpack_run (B : ℕ) (q : W) (p t : Bool) (v s j l : W)
    (hv : v.length≤B) (hs : s.length≤B) (hj : j.length+1≤B) :
    (unpack B).run (outer q [] (word p t v s j l))=staged q [] p t v s j l := by
  simp only [unpack,run_seq,run_prim,Prim.apply]
  rw [run_rdL (by decide) _ _ [v,s,t::j] l _ rfl (by decide) (by decide)
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl <;> simp_all <;> omega)
    (by simp [outer,Inline.layout,word,pack,encodeTuple_cons,encodeTuple_nil,List.append_assoc]) (by rfl)]
  funext i;fin_cases i <;> simp [outer,Inline.layout,staged,ld,updApp,word,pack]

def put (B : ℕ) : Prog 12 :=
  .prim (.consHead 2 6) ⨾ .prim (.copy 9 2) ⨾ .prim (.clear 2) ⨾ .prim (.snocHead 2 11) ⨾
    frmN 2 7 B ⨾ frmN 2 8 B ⨾ frmN 2 9 B ⨾ appendP 2 10 B ⨾ .prim (.clear 6) ⨾ .prim (.clear 11)

theorem put_run (B : ℕ) (q a : W) (p t : Bool) (v s j l : W)
    (hv : v.length≤B) (hs : s.length≤B) (hj : j.length+1≤B) (hl : l.length≤B) :
    (put B).run (staged q a p t v s j l)=outer q a (word p t v s j l) := by
  simp only [put,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=2) (a:=7) (by decide) _ _ (by simpa [staged,ld,updApp] using hv),
    run_frmN (o:=2) (a:=8) (by decide) _ _ (by simpa [staged,ld,updApp] using hs),
    run_frmN (o:=2) (a:=9) (by decide) _ _ (by simpa [staged,ld,updApp] using hj),
    run_appendP (by decide : (2:Fin 12)≠10)]
  funext i;fin_cases i <;> simp [staged,ld,updApp,outer,Inline.layout,word,pack,List.take_of_length_le hl,
    List.drop_eq_nil_of_le hl,List.append_assoc]

theorem unpack_shape (B : ℕ) : (unpack B).LoopFree ∧ (unpack B).CoinFree := by
  have a := cf_rdL (3:Fin 12) 5 (B+1) [7,8,9]
  constructor
  · simp [unpack,LoopFree,lf_rdL]
  · simp only [CoinFree] at *;simp [unpack,coinFreeB,a]

theorem put_shape (B : ℕ) : (put B).LoopFree ∧ (put B).CoinFree := by
  have a := cf_frmN (2:Fin 12) 7 B
  have b := cf_frmN (2:Fin 12) 8 B
  have c := cf_frmN (2:Fin 12) 9 B
  have d := coinFree_appendP (2:Fin 12) 10 B
  constructor
  · simp [put,LoopFree,lf_frmN,loopFree_appendP]
  · simp only [CoinFree] at *;simp [put,coinFreeB, *]

theorem count (B : ℕ) : (unpack B).pcount+(put B).pcount≤50*(B+2) := by
  simp [unpack,put,pcount,pcount_rdL,pcount_frmN,pcount_appendP];omega

end Foundations.SigChallengeIDJournalFrame
