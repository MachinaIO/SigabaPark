import Definitions.Def_Foundations_BLSRecognition
import Definitions.Def_Foundations_EtM_Machines

/-! # Bounded canonical two-field wire recognizer -/
namespace Foundations.BLSPairFormat
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open ElGamalM ROM GlueP GGMHM BLSRecognition

def Form (B : ℕ) (w : Word) := w.length≤B ∧ ∃ a b : Word, w=encodeTuple [a,b]

def check (B : ℕ) : Prog 42 :=
  .prim (.copy 14 0) ⨾ EtMM.pairP (B+1) ⨾
    .ifBit 23 (.prim (.cons 41 true)) (nop 41)

def body (B : ℕ) : Prog 42 :=
  .prim (.copy 9 0) ⨾ dropL 9 B ⨾ .ifBlank 9 (check B) (nop 41)

theorem flags (B : ℕ) : (body B).LoopFree ∧ (body B).CoinFree := by
  constructor
  · exact ⟨trivial,lf_dropL ..,⟨trivial,EtMM.lf_pairP _,trivial,trivial⟩,trivial⟩
  · unfold body check
    repeat' first | exact EtMM.cf_pairP _ | exact cf_dropL .. | exact rfl | apply EtMR.cf_seq2 | apply Bool.and_eq_true_iff.mpr | apply And.intro

noncomputable def machine (B : ℕ) := boundedM (body B) B

open Classical in
theorem law (B : ℕ) (w : Word) :
    (machine B).run w = PMF.pure (answer (decide (Form B w))) := by
  let v := w.take (B+1)
  let s := Function.update (inputStore (0:Fin 42) v) (9:Fin 42) (v.drop B)
  let u := Function.update s (14:Fin 42) v
  let z := run (EtMM.pairP (B+1)) u
  have clean (j : Fin 42) (a : j≠14) (b : j≠9) (c : j≠0) : u j=[] := by simp [u,s,inputStore,a,b,c,Function.update_apply]
  have h := (EtMM.run_pairP (B+1) u (clean _ (by decide) (by decide) (by decide))
    (clean _ (by decide) (by decide) (by decide)) (clean _ (by decide) (by decide) (by decide))
    (clean _ (by decide) (by decide) (by decide))).2.2
  have eq (a b : Word) : encodeTuple [a,b]=MultiTapeTM.frame a++MultiTapeTM.frame b := by
    simp [encodeTuple_cons,encodeTuple_nil]
  have fg : z 23=[decide (v=encodeTuple [z 16,z 17])] := by simpa [z,u,eq] using h.1
  have out : z 41=[] := (run_of_preserves _ (EtMM.lf_pairP _) (EtMM.pairP_preserves
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _) u).trans
    (clean _ (by decide) (by decide) (by decide))
  rw [machine,run_boundedM _ (flags B).1 (flags B).2,body,run_seq,run_prim,Prim.apply,run_seq,run_dropL]
  simp only [Function.update_self,Function.update_idem]
  change PMF.pure (run (.ifBlank 9 (check B) (nop 41)) s 41) = _
  rw [run_ifBlank]
  by_cases small : w.length≤B
  · have hv : v=w := List.take_of_length_le (by omega)
    have blank : s 9=[] := by simp [s,hv,List.drop_eq_nil_of_le small]
    rw [if_pos blank,check,run_seq,run_prim,Prim.apply]
    change PMF.pure (run (.ifBit 23 (.prim (.cons 41 true)) (nop 41)) z 41) = _
    rw [run_ifBit,fg]
    by_cases ok : Form B w
    · rw [show decide (Form B w) = true from decide_eq_true ok]
      obtain ⟨_,a,b,hab⟩ := ok
      have ha : a.length<B+1 := by rw [hab,PRFMAC.length_two] at small;omega
      have hb : b.length<B+1 := by rw [hab,PRFMAC.length_two] at small;omega
      have good := h.2 a b (by simpa [u,hv,←eq] using hab) ha hb
      change z 16=a ∧ z 17=b at good
      simp [hv,good.1,good.2,hab,answer,Form,small,run_prim,Prim.apply,out]
    · have bad : v≠encodeTuple [z 16,z 17] := by intro e;exact ok ⟨small,_,_,hv ▸ e⟩
      simp [bad,ok,answer,run_nop,out,hd]
  · have nonempty : s 9≠[] := by simp [s,v,List.drop_eq_nil_iff];omega
    rw [if_neg nonempty]
    simp [Form,small,s,inputStore,Function.update_apply,answer,run_nop]

noncomputable def recognizer (B : ℕ) : Recognizer (Form B) := ⟨machine B,law B⟩

theorem cost (B : ℕ) : (machine B).cost ≤ (GGMHM.KM+6*3^42*65*241)*(30*B+50)^2 := by
  apply (cost_boundedM_le _ (flags B).1 B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [body,check,pcount,pcount_dropL,EtMM.pcount_pairP,nop];omega

end Foundations.BLSPairFormat
