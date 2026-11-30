import Definitions.Def_Foundations_PKEHeaderForwardCore

/-! Decode the ordinary decryption result returned by the host. Verify its
success tag, header prefix and admissible remaining plaintext length before
releasing a message. -/
namespace Foundations.PKE.HeaderDecReturn
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR GlueP GGMHM
open HeaderDriver (Word)
open MerkleTree.MTP.Pattern (Pat fits wild_iff)

def lengths (p : Params) (C : ℕ) : List Pat := (HeaderAdmission.candidates p C).map (fun n => List.replicate n none)
theorem lengths_eq (p : Params) (C : ℕ) (w : Word) (hw : w.length≤C) :
    ((lengths p C).any fun s => fits s w)=decide (IsMsg p w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [lengths,HeaderAdmission.candidates,List.any_map,List.any_eq_true,Function.comp_def,
    List.mem_filter,List.mem_range,decide_eq_true_eq,wild_iff]
  change (∃ n, (n<C+1 ∧ n∈p.msgLens) ∧ w.length=n) ↔ w.length∈p.msgLens
  constructor
  · rintro ⟨_,⟨_,hn⟩,rfl⟩;exact hn
  · intro h;exact ⟨_,⟨by omega,h⟩,rfl⟩

def no : Prog 42 := .prim (.clear 1) ⨾ .prim (.cons 1 false)
def yes : Prog 42 := .prim (.copy 1 0) ⨾ .prim (.cons 1 true)
def answerP : Prog 42 := .ifBit 37 (.ifBit 4 (.ifBit 22 yes no) no) no ⨾ keepP [1,2]

theorem answer_law (s : Store 42) : answerP.run s =
    lv (if hd (s 37) && hd (s 4) && hd (s 22) then true::s 0 else [false]) (s 2) := by
  funext i
  simp only [answerP,run_seq,run_keepP,run_ifBit]
  by_cases a : hd (s 37) <;> by_cases b : hd (s 4) <;> by_cases c : hd (s 22) <;>
    by_cases f : i=1 <;> by_cases g : i=2 <;> simp_all [yes,no,run_seq,run_prim,Prim.apply,lv]

def program (p : Params) (D C : ℕ) : Prog 42 :=
  .prim (.copy 17 37) ⨾ .prim (.tail 17) ⨾ mvL 3 17 D ⨾ .prim (.eq 3 19 4) ⨾
  .prim (.copy 0 17) ⨾ HeaderAdmission.scan (lengths p C) ⨾ answerP

theorem law (p : Params) (D C : ℕ) (st d req z : Word) (hd' : d.length=D) (hz : z.length≤C) :
    (program p D C).run (Function.update (HeaderEncCall.staged st d req C) 37 z) =
      lv (AuthenticatedHeader.unpack p d z) st := by
  let s := Function.update (HeaderEncCall.staged st d req C) 37 z
  let a := (z.tail).take D
  let w := (z.tail).drop D
  have hw : w.length≤C := by simp [w];omega
  let t := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s 17 z) 17 z.tail) 3 a) 17 w) 4 [decide (a=d)]) 0 w
  have eq : (HeaderAdmission.scan (lengths p C)).run t=Function.update t 22 (if IsMsg p w then [true] else []) := by
    rw [HeaderAdmission.scan_law _ _ (by simp [t,s,HeaderEncCall.staged,lv])
      (by simp [t,s,HeaderEncCall.staged,lv])]
    simp only [t,Function.update_self,lengths_eq p C w hw,decide_eq_true_eq]
  change (program p D C).run s=_
  simp only [program,run_seq,run_prim,Prim.apply]
  rw [run_mvL (i:=3) (j:=17) (by decide)]
  change answerP.run ((HeaderAdmission.scan (lengths p C)).run t)=_
  rw [eq,answer_law]
  cases z with
  | nil => simp [t,s,hd,AuthenticatedHeader.unpack,encResult,HeaderEncCall.staged,lv]
  | cons b m =>
    cases b <;> simp [t,s,a,w,hd,AuthenticatedHeader.unpack,encResult,HeaderEncCall.staged,lv,hd'] <;>
      split_ifs <;> simp_all

theorem flags (p : Params) (D C : ℕ) : (program p D C).LoopFree ∧ (program p D C).CoinFree := by
  have l : answerP.LoopFree :=
    ⟨⟨⟨⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩,lf_keepP _⟩
  have cf : answerP.CoinFree := cf_seq2 (by rfl) (cf_keepP _)
  exact ⟨⟨trivial,trivial,lf_mvL ..,trivial,trivial,(HeaderAdmission.scan_flags _).1,l⟩,
    cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (cf_mvL ..) (cf_seq2 rfl (cf_seq2 rfl
      (cf_seq2 (HeaderAdmission.scan_flags _).2 cf)))))⟩

end Foundations.PKE.HeaderDecReturn
