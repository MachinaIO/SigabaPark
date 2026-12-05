import Definitions.Def_Foundations_MACChallengeIDSessionJournal
import Definitions.Def_Foundations_VerificationDenyTape

/-! # Native MAC journal inside the identification host packet

The first frame contains the session state. The suffix stores framed
challenge/tag pairs in reverse chronological order. Lookup and insertion
preserve every bit of the session state, including the retained candidate.
The query register holds the exact two-field primitive submission.
-/
namespace Foundations.MACChallengeIDLocalJournalTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer)
open VerificationDenyTape (history pair)
open MultiTapeTM (frame)
abbrev Log := List (W × W)

def packet (base : W) (xs : Log) := frame base ++ history xs.reverse
def staged (q a base h : W) : Store 12 := Function.update (outer q a h) 8 base
def unpack (B : ℕ) : Prog 12 := rdN 8 2 9 (B+1)
def pack (B : ℕ) : Prog 12 :=
  .prim (.copy 9 2) ⨾ .prim (.clear 2) ⨾ frmN 2 8 B ⨾ appendP 2 9 B

theorem unpack_run (B : ℕ) (q base h : W) (hb : base.length≤B) :
    (unpack B).run (outer q [] (frame base++h))=staged q [] base h := by
  rw [unpack,run_rdN (by decide) (by decide) (by decide) base h _ _ rfl rfl (by omega)]
  funext i;fin_cases i <;> rfl

theorem pack_run (B : ℕ) (q a base h : W) (hb : base.length≤B) (hh : h.length≤B) :
    (pack B).run (staged q a base h)=outer q a (frame base++h) := by
  simp only [pack,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=2) (a:=8) (by decide) _ _ (by simpa [staged] using hb),run_appendP (by decide)]
  funext i;fin_cases i <;> simp [staged,outer,Inline.layout,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]

theorem inside (P : Prog 6) (q a a' base h h' : W)
    (eq : P.run (Inline.layout (m:=3) q a h)=Inline.layout q a' h') :
    (P.map SigChallengeIDJournalAllocate.emb).run (staged q a base h)=staged q a' base h' := by
  open SigChallengeIDJournalAllocate in
    rw [run_map inject,show staged q a base h ∘ emb=Inline.layout (m:=3) q a h by funext i;fin_cases i <;> rfl,eq]
    funext i
    by_cases hi : i.val<6
    · let j : Fin 6 := ⟨i.val,hi⟩
      change _ = _
      rw [show i=emb j from rfl,inject.extend_apply]
      exact (show ∀ k : Fin 6,Inline.layout (m:=3) q a' h' k=staged q a' base h' (emb k) by intro k;fin_cases k <;> rfl) j
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨j,rfl⟩;exact hi j.isLt)]
      fin_cases i <;> first | rfl | exact False.elim (hi (by decide))

def prepend (B : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ .prim (.clear 2) ⨾ .prim (.copy 4 0) ⨾ frmN 2 4 B ⨾ appendP 2 3 B

theorem prepend_run (B : ℕ) (q h : W) (hq : q.length≤B) (hh : h.length≤B) :
    (prepend B).run (Inline.layout (m:=3) q [] h)=Inline.layout q [] (frame q++h) := by
  simp only [prepend,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=2) (a:=4) (by decide) _ _ (by simpa [Inline.layout] using hq),run_appendP (by decide)]
  funext i;fin_cases i <;> simp [Inline.layout,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]

def program (insert : Bool) (B R T : ℕ) : Prog 12 := unpack B ⨾
  ((if insert then prepend B else RejectionTape.program R T).map SigChallengeIDJournalAllocate.emb) ⨾ pack B

theorem insert_run (B R T : ℕ) (base : W) (xs : Log) (z : W × W)
    (hb : base.length≤B) (hf : (frame (pair z)++history xs.reverse).length≤B) :
    (program true B R T).run (outer (pair z) [] (packet base xs))=
      outer (pair z) [] (packet base (xs++[z])) := by
  have lens := hf
  simp only [List.length_append,MultiTapeTM.length_frame] at lens
  simp only [program,ite_true,Bool.true_eq,run_seq,packet]
  rw [unpack_run _ _ _ _ hb,inside _ _ _ _ _ _ _ (prepend_run B (pair z) _ (by omega) (by omega)),pack_run _ _ _ _ _ hb hf]
  simp [history,encodeTuple_cons]

theorem lookup_run (B R T : ℕ) (base : W) (xs : Log) (z : W × W)
    (hb : base.length≤B) (hh : (history xs.reverse).length≤B) (ht : xs.length≤T)
    (hr : ∀ v∈xs,(pair v).length<R) :
    (program false B R T).run (outer (pair z) [] (packet base xs))=
      outer (pair z) (if z∈xs then [] else [false]) (packet base xs) := by
  have e := RejectionTape.law R T (xs.reverse.map pair) (pair z) (by simpa using ht) (by
    intro w hw;obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw;exact hr v (by simpa using hv))
  have mem : pair z∈xs.reverse.map pair ↔ z∈xs := by
    simpa [pair] using VerificationDenyTape.mem xs.reverse z.1 z.2
  simp only [program,Bool.false_eq_true,ite_false,run_seq,packet]
  rw [unpack_run _ _ _ _ hb,inside _ (pair z) [] _ base (history xs.reverse) (history xs.reverse) e,pack_run _ _ _ _ _ hb hh]
  simp [RejectionRouter.rejectWord]
  exact congrArg (fun a => outer (pair z) a (frame base++history xs.reverse)) (if_congr mem rfl rfl)

end Foundations.MACChallengeIDLocalJournalTape
