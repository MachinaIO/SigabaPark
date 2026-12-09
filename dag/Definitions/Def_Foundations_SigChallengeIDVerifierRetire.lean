import Definitions.Def_Foundations_SigChallengeIDSharedOpenPorts

/-! # Native verifier-finish journal transition for Attack Game 18.3

Live rows have a fixed challenge width and retain their opening phase.
A successful indexed read returns the entire live row and replaces just
that entry by the closed marker. Closed, missing and malformed indices
leave the framed count and every journal entry unchanged.
-/
namespace Foundations.SigChallengeIDVerifierRetire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM ElGamalM Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row row journal)
open SigChallengeIDJournalFrame (outer)
open MultiTapeTM (frame)
def regs (q old idx cursor pre : W) : Store 12 :=
  Function.update (Function.update (Function.update (outer q [] old) 3 idx) 4 cursor) 5 pre
def good (n : ℕ) (xs : List Row) := ∀ c b,some (c,b)∈xs → c.length=n
def width (n : ℕ) := 2*n+3
theorem row_length (n : ℕ) (c : W) (b : Bool) (h : c.length=n) : (row (some (c,b))).length=width n := by
  simp [row,width,h]

def moveP (n : ℕ) : Prog 12 := .ifBit 4 (mvL 5 4 (width n)) (mvL 5 4 1)
def claimP (n B : ℕ) : Prog 12 := .ifBit 4
  (mvL 1 4 (width n) ⨾ .prim (.copy 2 5) ⨾ .prim (.snoc 2 false) ⨾ appendP 2 4 B) (Prog.nop 1)
def scan (n B : ℕ) : ℕ → Prog 12
  | 0 => .ifBlank 3 (claimP n B) (Prog.nop 1)
  | k+1 => .ifBlank 3 (claimP n B) (.ifBit 3 (.ifBlank 4 (Prog.nop 1)
      (moveP n ⨾ .prim (.tail 3) ⨾ scan n B k)) (Prog.nop 1))
def clean : Prog 12 := .prim (.clear 3) ⨾ .prim (.clear 4) ⨾ .prim (.clear 5)
def start (B : ℕ) : Prog 12 :=
  .prim (.copy 3 0) ⨾ .prim (.copy 4 2) ⨾ rdN 6 4 7 (B+1) ⨾ frmN 5 6 B
def program (n B : ℕ) := start B ⨾ scan n B B ⨾ clean

def answer (old pre : W) : W → List Row → W × W
  | [], some z::xs => (row (some z), pre++false::xs.flatMap row)
  | true::idx, x::xs => answer old (pre++row x) idx xs
  | _,_ => ([],old)

theorem trim (q st idx cursor pre : W) : clean.run (regs q st idx cursor pre)=outer q [] st := by
  funext i;fin_cases i <;> simp [clean,regs,outer,Inline.layout,run_seq,run_prim,Prim.apply]

theorem moved (q old idx pre : W) (x : Row) (xs : List Row) (n : ℕ) (h : good n (x::xs)) :
    (moveP n).run (regs q old idx ((x::xs).flatMap row) pre)=regs q old idx (xs.flatMap row) (pre++row x) := by
  cases x with
  | none =>
    rw [moveP,run_ifBit,if_neg (by change ¬false=true;decide),run_mvL (by decide)]
    funext i;fin_cases i <;> simp [regs,row]
  | some z =>
    obtain ⟨c,b⟩ := z
    have len := row_length n c b (h c b (by simp))
    rw [moveP,run_ifBit,if_pos (by rfl),run_mvL (by decide),←len]
    funext i;fin_cases i <;> simp [regs,List.take_left]

theorem claimed (q old pre : W) (xs : List Row) (n B : ℕ) (h : good n xs) (fit : (xs.flatMap row).length≤B) :
    clean.run ((claimP n B).run (regs q old [] (xs.flatMap row) pre)) =
      outer q (answer old pre [] xs).1 (answer old pre [] xs).2 := by
  cases xs with
  | nil => rw [claimP,run_ifBit,if_neg (by change ¬false=true;decide),run_nop,trim];rfl
  | cons x xs =>
    cases x with
    | none => rw [claimP,run_ifBit,if_neg (by change ¬false=true;decide),run_nop,trim];rfl
    | some z =>
      obtain ⟨c,b⟩ := z
      have len := row_length n c b (h c b (by simp))
      have tail : (xs.flatMap row).length≤B := by simp only [List.flatMap_cons,List.length_append] at fit;omega
      rw [claimP,run_ifBit,if_pos (by rfl)]
      simp only [run_seq,run_prim,Prim.apply,run_mvL (by decide : (1:Fin 12)≠4),
        run_appendP (by decide : (2:Fin 12)≠4),←len,clean]
      funext i;fin_cases i <;> simp [regs,outer,Inline.layout,answer,List.take_of_length_le tail,
        List.drop_eq_nil_of_le tail,List.append_assoc,run_seq,run_prim,Prim.apply]

theorem scan_run (n B k : ℕ) (q old pre idx : W) (xs : List Row) (h : good n xs)
    (fit : (xs.flatMap row).length≤B) (hi : idx.length≤k) :
    clean.run ((scan n B k).run (regs q old idx (xs.flatMap row) pre)) =
      outer q (answer old pre idx xs).1 (answer old pre idx xs).2 := by
  induction k generalizing pre idx xs with
  | zero =>
    obtain rfl : idx=[] := List.length_eq_zero_iff.mp (by omega)
    rw [scan,run_ifBlank,if_pos (by simp [regs]),claimed _ _ _ _ _ _ h fit]
  | succ k ih =>
    cases idx with
    | nil => rw [scan,run_ifBlank,if_pos (by simp [regs]),claimed _ _ _ _ _ _ h fit]
    | cons b idx =>
      cases b
      · rw [scan,run_ifBlank,if_neg (by simp [regs]),run_ifBit,if_neg (by change ¬false=true;decide),run_nop,trim]
        cases xs <;> rfl
      · cases xs with
        | nil => rw [scan,run_ifBlank,if_neg (by simp [regs]),run_ifBit,if_pos (by rfl),run_ifBlank,if_pos (by rfl),run_nop,trim];rfl
        | cons x xs =>
          have ne : (x::xs).flatMap row≠[] := by cases x <;> simp [row]
          rw [scan,run_ifBlank,if_neg (by simp [regs]),run_ifBit,if_pos (by rfl),run_ifBlank,if_neg (by exact ne),
            run_seq,moved _ _ _ _ _ _ _ h,run_seq,run_prim]
          have eq : (Prim.tail 3).apply (regs q old (true::idx) (xs.flatMap row) (pre++row x))=
              regs q old idx (xs.flatMap row) (pre++row x) := by funext i;fin_cases i <;> simp [regs,Prim.apply]
          rw [eq,ih _ _ _ (fun c b hc => h c b (by simp [hc]))
            (by simp only [List.flatMap_cons,List.length_append] at fit;omega) (by simp at hi;omega)]
          rfl

theorem start_run (B : ℕ) (q : W) (xs : List Row) (hx : xs.length≤B) :
    (start B).run (outer q [] (journal xs))=regs q (journal xs) q (xs.flatMap row) (frame (unary xs.length)) := by
  simp only [start,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=6) (x:=4) (d:=7) (by decide) (by decide) (by decide) (unary xs.length) (xs.flatMap row) _ _
    (by simp [outer,Inline.layout,journal]) (by rfl) (by simp [unary];omega),
    run_frmN (by decide) _ _ (by simpa [outer,Inline.layout,unary] using hx)]
  funext i;fin_cases i <;> simp [outer,Inline.layout,regs]

theorem law (n B : ℕ) (q : W) (xs : List Row) (h : good n xs) (hq : q.length≤B) (ht : (journal xs).length≤B) :
    (program n B).run (outer q [] (journal xs)) =
      let r := answer (journal xs) (frame (unary xs.length)) q xs
      outer q r.1 r.2 := by
  have bound : 2*xs.length+1+(xs.flatMap row).length≤B := by simpa only [journal,List.length_append,
    MultiTapeTM.length_frame,unary,List.length_replicate] using ht
  rw [program,run_seq,start_run _ _ _ (by omega),run_seq,scan_run _ _ _ _ _ _ _ _ h (by omega) hq]

end Foundations.SigChallengeIDVerifierRetire
