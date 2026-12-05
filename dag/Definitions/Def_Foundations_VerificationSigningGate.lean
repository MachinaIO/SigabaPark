import Definitions.Def_Foundations_VerificationSelectedPort
import Definitions.Def_Foundations_VerificationSelectorExit

/-! Finite length admission and the signing-slot countdown in the selector journal. -/
namespace Foundations.VerificationSigningGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open VerificationReplay (W)
open VerificationCapture (Cursor wire)
open MACChallengeIDLocalJournalTape (staged)
def mark (lens : Finset ℕ) (i : ℕ) : W := if i∈lens then [true] else []
def scan (lens : Finset ℕ) (i : ℕ) : ℕ → Prog 12
  | 0 => putW 11 (mark lens i)
  | t+1 => .ifBlank 10 (putW 11 (mark lens i)) (.prim (.tail 10) ⨾ scan lens (i+1) t)
theorem scan_run (lens : Finset ℕ) (t i : ℕ) (s : Store 12) (h : (s 10).length≤t) :
    (scan lens i t).run s=Function.update (Function.update s 10 []) 11 (mark lens (i+(s 10).length)) := by
  induction t generalizing s i with
  | zero =>
    have hz : s 10=[] := List.length_eq_zero_iff.mp (by omega)
    rw [scan,run_putW,show Function.update s 10 []=s by rw [←hz,Function.update_eq_self],hz];simp
  | succ t ih =>
    rw [scan,run_ifBlank]
    split
    · rename_i hz
      rw [run_putW,show Function.update s 10 []=s by rw [←hz,Function.update_eq_self],hz];simp
    · rename_i hn
      have len := List.length_pos_iff.mpr hn
      rw [run_seq,run_prim,ih _ _ (by simp [Prim.apply];omega)]
      simp [Prim.apply,Function.update_idem,List.length_tail]
      congr 2 <;> omega
def gate (lens : Finset ℕ) (T : ℕ) : Prog 12 :=
  .ifBit 8 (Prog.nop 8) (.prim (.tail 8) ⨾ .ifBlank 8 (.prim (.cons 8 true))
    (.prim (.copy 10 0) ⨾ scan lens 0 T))
def allowed (p : MAC.Params) (q : W) : Cursor → W
  | .live (_+1) => mark p.msgLens q.length
  | _ => []
def mid (q log : W) (v : Cursor) (p : MAC.Params) :=
  Function.update (staged q [] (wire (VerificationCapture.step v true q)) log) 11 (allowed p q v)
theorem law (p : MAC.Params) (T : ℕ) (q log : W) (v : Cursor) (hq : q.length≤T) :
    (gate p.msgLens T).run (staged q [] (wire v) log)=mid q log v p := by
  cases v with
  | closed z => simp [gate,run_ifBit,hd,wire,mid,VerificationCapture.step,allowed,run_nop,staged];rfl
  | live i =>
    cases i with
    | zero =>
      simp [gate,run_ifBit,run_seq,run_prim,Prim.apply,run_ifBlank,wire,mid,VerificationCapture.step,allowed,hd,staged]
      rfl
    | succ i =>
      have e : (Prim.tail (8:Fin 12)).apply (staged q [] (wire (.live (i+1))) log)=staged q [] (wire (.live i)) log := by
        funext j;fin_cases j <;> simp [Prim.apply,staged,wire,List.replicate_succ]
      rw [gate,run_ifBit,if_neg (by simp [staged,wire,hd]),run_seq,run_prim,e,run_ifBlank,if_neg (by simp [staged,wire]),
        run_seq,run_prim,scan_run _ _ _ _ (by simpa [Prim.apply,staged,SigChallengeIDJournalFrame.outer,Inline.layout] using hq)]
      funext j;fin_cases j <;> simp [mid,allowed,VerificationCapture.step,Prim.apply,staged,SigChallengeIDJournalFrame.outer,Inline.layout]
theorem flags (lens : Finset ℕ) (T : ℕ) : (gate lens T).LoopFree ∧ (gate lens T).CoinFree := by
  have h (i : ℕ) : (scan lens i T).LoopFree ∧ (scan lens i T).CoinFree := by
    induction T generalizing i with
    | zero => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
    | succ t ih =>
      have f := coinFree_putW (11:Fin 12) (mark lens i)
      have a := ih (i+1)
      refine ⟨⟨loopFree_putW ..,trivial,a.1⟩,?_⟩
      simp only [CoinFree] at *
      simp [scan,CoinFree,coinFreeB,f,a.2]
  obtain ⟨lf,cf⟩ := h 0
  refine ⟨⟨trivial,trivial,trivial,trivial,lf⟩,?_⟩
  simp only [CoinFree] at *
  simp [gate,CoinFree,coinFreeB,Prog.nop,cf]
end Foundations.VerificationSigningGate
