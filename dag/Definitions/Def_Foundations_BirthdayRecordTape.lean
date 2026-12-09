import Definitions.Def_Foundations_RejectionBudget
import Definitions.Def_Foundations_DistinctDigestSearch

/-! Boneh–Shoup Lemma 8.2, p. 294. Fixed-width records contain the sampled
message followed by its digest. A nine-tape program loads two records and
writes the encoded witness if their messages differ and digests agree. -/
namespace Foundations.BirthdayRecordTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM
abbrev W := List Bool

def msg (w : W) (n t i : ℕ) := (w.drop (i*(n+t))).take n
def dig (w : W) (n t i : ℕ) := ((w.drop (i*(n+t))).drop n).take t

def readRow (m h : Fin 9) (n t i : ℕ) : Prog 9 :=
  .prim (.copy 1 0) ⨾ appendP 7 1 (i*(n+t)) ⨾ .prim (.clear 7) ⨾
    .prim (.clear m) ⨾ appendP m 1 n ⨾ .prim (.clear h) ⨾ appendP h 1 t

def load (s : Store 9) (m h : Fin 9) (n t i : ℕ) :=
  Function.update (Function.update (Function.update (Function.update s 7 [])
    m (msg (s 0) n t i)) h (dig (s 0) n t i)) 1 ((((s 0).drop (i*(n+t))).drop n).drop t)

theorem read_law (m h : Fin 9) (hm : m ≠ 1) (hh : h ≠ 1) (hmh : m ≠ h)
    (n t i : ℕ) (s : Store 9) : (readRow m h n t i).run s = load s m h n t i := by
  simp only [readRow,run_seq,run_prim,run_appendP (by decide : (7:Fin 9) ≠ 1),run_appendP hm,run_appendP hh,
    Prim.apply,Function.update_self,Function.update_of_ne hm.symm,Function.update_of_ne hh.symm,
    Function.update_of_ne (by decide : (1:Fin 9) ≠ 7),List.nil_append]
  funext j
  by_cases hj : j = 1 <;> by_cases hjh : j = h <;> by_cases hjm : j = m <;> by_cases hj7 : j = 7 <;>
    simp_all [load,msg,dig,Function.update_apply]

def writePair (n : ℕ) : Prog 9 :=
  .prim (.clear 2) ⨾ frmN 2 3 n ⨾ frmN 2 5 n

def test (n t i j : ℕ) : Prog 9 :=
  readRow 3 4 n t i ⨾ readRow 5 6 n t j ⨾ .prim (.eq 4 6 8) ⨾
    .ifBit 8 (.prim (.eq 3 5 8) ⨾ .ifBit 8 (Prog.nop 2) (writePair n)) (Prog.nop 2)

abbrev accept (w : W) (n t i j : ℕ) := dig w n t i = dig w n t j ∧ msg w n t i ≠ msg w n t j

theorem write_law (n : ℕ) (s : Store 9) (h₁ : (s 3).length ≤ n) (h₂ : (s 5).length ≤ n) :
    (writePair n).run s 0 = s 0 ∧ (writePair n).run s 2 = encodeTuple [s 3,s 5] := by
  simp only [writePair,run_seq,run_prim]
  rw [run_frmN (by decide : (2:Fin 9) ≠ 3) _ _ (by simpa [Prim.apply] using h₁),
      run_frmN (by decide : (2:Fin 9) ≠ 5) _ _ (by simpa [Prim.apply] using h₂)]
  simp [Prim.apply,Prog.encodeTuple_cons,Prog.encodeTuple_nil]

theorem test_law (n t i j : ℕ) (s : Store 9) :
    (test n t i j).run s 0 = s 0 ∧ (test n t i j).run s 2 =
      if accept (s 0) n t i j then encodeTuple [msg (s 0) n t i,msg (s 0) n t j] else s 2 := by
  let v := load (load s 3 4 n t i) 5 6 n t j
  let z := (Prim.eq 4 6 8).apply v
  let u := (Prim.eq 3 5 8).apply z
  have hl := write_law n u (by simp [u,z,v,Prim.apply,load,msg,List.length_take_le]) (by simp [u,z,v,Prim.apply,load,msg,List.length_take_le])
  simp only [test,run_seq,read_law 3 4 (by decide) (by decide) (by decide),
    read_law 5 6 (by decide) (by decide) (by decide),run_prim,run_ifBit]
  by_cases heq : dig (s 0) n t i = dig (s 0) n t j <;> by_cases hm : msg (s 0) n t i = msg (s 0) n t j <;>
    simp_all [u,z,v,Prim.apply,load,accept,heq,hm,Prog.run_nop,hd,List.headD]

theorem read_lf (m h : Fin 9) (n t i : ℕ) : (readRow m h n t i).LoopFree := by
  simp [readRow,LoopFree,loopFree_appendP]
theorem read_cf (m h : Fin 9) (n t i : ℕ) : (readRow m h n t i).CoinFree := by
  have a := coinFree_appendP (7:Fin 9) 1 (i*(n+t))
  have b := coinFree_appendP m 1 n
  have c := coinFree_appendP h 1 t
  simp_all [readRow,CoinFree,coinFreeB]
theorem test_lf (n t i j : ℕ) : (test n t i j).LoopFree := by
  simp [test,writePair,LoopFree,read_lf,Prog.nop,lf_frmN]
theorem test_cf (n t i j : ℕ) : (test n t i j).CoinFree := by
  have a := read_cf 3 4 n t i
  have b := read_cf 5 6 n t j
  have c := cf_frmN (2:Fin 9) 3 n
  have d := cf_frmN (2:Fin 9) 5 n
  simp_all [test,writePair,Prog.nop,CoinFree,coinFreeB]

theorem test_count (n t i j : ℕ) :
    (test n t i j).pcount ≤ 32*(1+n+t+(i+j)*(n+t)) := by
  simp [test,readRow,writePair,pcount,Prog.nop,pcount_frmN]; nlinarith

end Foundations.BirthdayRecordTape
