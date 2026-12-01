import Definitions.Def_Foundations_FSOneSession
import Definitions.Def_Foundations_GlueP

/-! # Response tape of the one-session Fiat–Shamir soundness reduction
The tape takes the committed address, the verifier challenge and the candidate
from the resumed run. It emits a tagged response exactly when both comparisons
succeed. An empty successful response remains distinguishable from failure. -/
namespace Foundations.FSSessionReplyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGMHM GlueP ROM
open FiatShamirROMSound FSHistorySound

def B (n : ℕ) := 32*(n+1)
def code (n : ℕ) : Prog 42 :=
  frmL 8 (B n) [4,5] ⨾ .prim (.eq 8 2 9) ⨾ .prim (.eq 3 7 10) ⨾
    .ifBit 1 (.ifBit 9 (.ifBit 10 (.prim (.snoc 41 true) ⨾ mvL 41 6 (B n)) (Prog.nop 41))
      (Prog.nop 41)) (Prog.nop 41)

def fields (q c : Word) (out : Candidate) : List Word :=
  match out with
  | none => [[false],q,c,[],[],[],[]]
  | some (y,t,z,d) => [[true],q,c,y,t,z,d]

def result : Option Word → Word
  | none => []
  | some z => true::z

theorem shape (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have hf := cf_frmL (8:Fin 42) (B n) [4,5]
  have hm := cf_mvL (41:Fin 42) 6 (B n)
  simp only [CoinFree] at *
  simp [code,LoopFree,coinFreeB,Prog.nop,lf_mvL,lf_frmL,hf,hm]

noncomputable def machine (n : ℕ) := parseM [1,2,3,4,5,6,7] (code n) (B n) (B n)

theorem law (n : ℕ) (q : Port) (c : Word) (s s' : ROM.State) (out : Candidate)
    (fit : ∀ w ∈ fields q.2 c out, w.length ≤ n) :
    (machine n).run (encodeTuple (fields q.2 c out)) =
      PMF.pure (result (FSOneSession.response q s c (out,s'))) := by
  cases out with
  | none =>
    have hq := fit q.2 (by simp [fields]); have hc := fit c (by simp [fields])
    rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
      (by intro w hw; have := fit w hw; unfold B; omega)
      (by simp [fields,encodeTuple_cons,encodeTuple_nil,B]; omega)]
    simp only [code,run_seq]
    rw [run_frmL_full _ _ [4,5] _ (by decide) (by decide) (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [fields,ld,updApp,B,Function.update_apply])]
    simp [fields,FSOneSession.response,result,clrL,run_prim,run_ifBit,ld,updApp,Prim.apply,Function.update_apply,run_nop]
  | some r =>
    obtain ⟨y,t,z,d⟩ := r
    have hq := fit q.2 (by simp [fields]); have hc := fit c (by simp [fields])
    have hy := fit y (by simp [fields]); have ht := fit t (by simp [fields])
    have hz := fit z (by simp [fields]); have hd := fit d (by simp [fields])
    rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
      (by intro w hw; have := fit w hw; unfold B; omega)
      (by simp [fields,encodeTuple_cons,encodeTuple_nil,B]; omega)]
    simp only [code,run_seq]
    rw [run_frmL_full _ _ [4,5] _ (by decide) (by decide) (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [fields,ld,updApp,B,Function.update_apply] <;> omega)]
    have hle : z.length ≤ B n := by unfold B; omega
    by_cases addr : q.2=encodeTuple [y,t] <;> by_cases ch : c=d <;>
      simp [fields,FSOneSession.response,result,clrL,run_prim,run_ifBit,ld,updApp,Prim.apply,
        Function.update_apply,run_nop,run_seq,run_mvL (i:=(41 : Fin 42)) (j:=6) (by decide),List.take_of_length_le hle,
        addr,ch,eq_comm]

theorem cost (n : ℕ) : (machine n).cost ≤ KM*(100*(B n+1))^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_frmL,pcount_mvL,Prog.nop]; omega
end Foundations.FSSessionReplyTape
