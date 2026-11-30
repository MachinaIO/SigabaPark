import Definitions.Def_Foundations_SigChallengeIDRespondPrimitive
import Definitions.Def_Foundations_HashSign_SParse

/-! # Two-field request decoder for the response and finish channels
The decoder keeps the query and session packet intact. Register six distinguishes a
valid empty pair from a rejected request. On rejection both decoded fields are erased.
-/
namespace Foundations.SigChallengeIDRequestPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (unframe dropFrame frame)

def decoded (q : W) := [unframe q,unframe (dropFrame q)]
def valid (q : W) := decide (encodeTuple (decoded q)=q)

theorem parser (q : W) : decodeArgs 2 q=if valid q then some (decoded q) else none := by
  by_cases h : encodeTuple (decoded q)=q
  · have e := CPACipher.decodeArgs_encodeTuple (decoded q)
    rw [h] at e
    rw [if_pos (show valid q=true from decide_eq_true h)]
    exact e
  · have hn : ¬∃ xs : List W,xs.length=2 ∧ encodeTuple xs=q := by
      rintro ⟨xs,hl,rfl⟩
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
      simp [decoded,encodeTuple_cons,encodeTuple_nil] at h
    simp [valid,h,decodeArgs,hn]

def stage (q st i z : W) (ok : Bool) : Store 12 :=
  Function.update (Function.update (Function.update (outer q [] st) 4 i) 5 z) 6 [ok]

def readP (B : ℕ) : Prog 12 :=
  .prim (.copy 3 0) ⨾ rdN 4 3 9 (B+1) ⨾ rdN 5 3 9 (B+1) ⨾ .prim (.clear 3) ⨾
  .prim (.copy 8 4) ⨾ frmN 7 8 B ⨾ .prim (.copy 10 5) ⨾ frmN 7 10 B ⨾
  .prim (.eq 7 0 6) ⨾ .prim (.clear 7)

def program (B : ℕ) : Prog 12 := readP B ⨾ .ifBit 6 (Prog.nop 1) (.prim (.clear 4) ⨾ .prim (.clear 5))

private theorem length_unframe : ∀ q : W,(unframe q).length≤q.length
  | true :: _ :: xs => by simp only [unframe,List.length_cons];have := length_unframe xs;omega
  | [] | [true] | false :: _ => by simp [unframe]

theorem read_run (B : ℕ) (q st : W) (hq : q.length≤B) :
    (readP B).run (outer q [] st)=stage q st (unframe q) (unframe (dropFrame q)) (valid q) := by
  have h₁ := (length_unframe q).trans hq
  have hd := (HashSignS.length_dropFrame_le q).trans hq
  have h₂ := (length_unframe (dropFrame q)).trans hd
  simp only [readP,run_seq,run_prim,Prim.apply]
  rw [HashSignS.run_rdN_gen (o:=4) (x:=3) (d:=9) (by decide) (by decide) (by decide) _ _ rfl (by simpa [outer,Inline.layout] using Nat.lt_succ_of_le hq),
    HashSignS.run_rdN_gen (o:=5) (x:=3) (d:=9) (by decide) (by decide) (by decide) _ _ rfl (by simpa [outer,Inline.layout] using Nat.lt_succ_of_le hd),
    run_frmN (o:=7) (a:=8) (by decide) _ _ (by simpa [outer,Inline.layout] using h₁),
    run_frmN (o:=7) (a:=10) (by decide) _ _ (by simpa [outer,Inline.layout] using h₂)]
  funext i;fin_cases i <;> simp [stage,outer,Inline.layout,valid,decoded,encodeTuple_cons,encodeTuple_nil]

theorem law (B : ℕ) (q st : W) (hq : q.length≤B) :
    (program B).run (outer q [] st)=
      match decodeArgs 2 q with
      | some [i,z] => stage q st i z true
      | _ => stage q st [] [] false := by
  rw [program,run_seq,read_run B q st hq,parser,run_ifBit]
  cases h : valid q <;> simp [stage,decoded,hd,run_nop,run_seq,run_prim,Prim.apply]
  funext i;fin_cases i <;> rfl

theorem resources (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree ∧ (program B).pcount≤40*(B+2) := by
  have d := cf_rdN (4:Fin 12) 3 9 (B+1)
  have e := cf_rdN (5:Fin 12) 3 9 (B+1)
  have f := cf_frmN (7:Fin 12) 8 B
  have g := cf_frmN (7:Fin 12) 10 B
  refine ⟨?_,?_,?_⟩
  · simp [program,readP,LoopFree,lf_rdN,lf_frmN,Prog.nop]
  · simp only [CoinFree] at *;simp [program,readP,coinFreeB,Prog.nop, *]
  · simp [program,readP,pcount,pcount_rdN,pcount_frmN,Prog.nop];omega

end Foundations.SigChallengeIDRequestPacket
