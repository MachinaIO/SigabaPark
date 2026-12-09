import Definitions.Def_Foundations_SigChallengeIDResponseCost
import Definitions.Def_Foundations_SigncryptionIdentityCut

/-! # Identity admission on the protected-AE forwarding path
A one-bit tape remembers a successful selection. The public hash and
selection ports can always run; other ports forward only after admission.
The bit is set when the selection oracle returns its nonempty key packet. -/
namespace Foundations.SigncryptionGateTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM ROM

def flag (b : Bool) : Word := if b then [true] else []
def arm (always : Bool) : Prog 24 :=
  if always then NumberKit.emitW 19 [true] else .prim (.copy 19 2)
def prep (always : Bool) (Q L : ℕ) : Prog 24 :=
  .prim (.copy 22 0) ⨾ frmN 21 22 Q ⨾ NumberKit.emitW 21 (List.replicate L true) ⨾ arm always
def updateFlag (select : Bool) : Prog 24 :=
  if select then .ifBlank 20 (Prog.nop 23) (.prim (.clear 2) ⨾ NumberKit.emitW 2 [true]) else Prog.nop 23
def post (select : Bool) : Prog 24 :=
  .prim (.copy 1 20) ⨾ updateFlag select ⨾ .prim (.clear 19) ⨾ .prim (.clear 20) ⨾ .prim (.clear 21)
def admit (select live : Bool) (w : Word) := live || (select && !w.isEmpty)
def ready (always live : Bool) (q : Word) (L : ℕ) : Store 24 :=
  Function.update (Function.update (Inline.layout (m:=21) q [] (flag live)) 21
    (MultiTapeTM.frame q ++ List.replicate L true)) 19 (flag (always || live))

theorem shape (always select : Bool) (Q L : ℕ) :
    ((prep always Q L).LoopFree ∧ (prep always Q L).CoinFree) ∧ ((post select).LoopFree ∧ (post select).CoinFree) := by
  constructor
  · have f := cf_frmN (21 : Fin 24) 22 Q
    have g := NumberKit.coinFree_emitW (21 : Fin 24) (List.replicate L true)
    have g' := NumberKit.coinFree_emitW (19 : Fin 24) [true]
    cases always <;> simp [prep,arm,LoopFree,lf_frmN,DHM.lf_emitW,CoinFree,coinFreeB] at * <;> simp_all
  · have g := NumberKit.coinFree_emitW (2 : Fin 24) [true]
    cases select <;> simp [post,updateFlag,Prog.nop,LoopFree,DHM.lf_emitW,CoinFree,coinFreeB] at * <;> simp_all

theorem prepared (always live : Bool) (Q L : ℕ) (q : Word) (hq : q.length≤Q) :
    (prep always Q L).run (Inline.layout (m:=21) q [] (flag live))=ready always live q L := by
  simp only [prep,run_seq,run_prim]
  rw [run_frmN (by decide) _ _ (by simpa [Prim.apply,Inline.layout] using hq),NumberKit.run_emitW]
  cases always <;> funext j <;> fin_cases j <;> simp [arm,ready,flag,Inline.layout,run_prim,Prim.apply,NumberKit.run_emitW]

theorem returned (always live select : Bool) (q w : Word) (L : ℕ) :
    (post select).run (Function.update (ready always live q L) 20 w)=
      Inline.layout (m:=21) q w (flag (admit select live w)) := by
  cases select <;> cases w <;> funext j <;> fin_cases j <;>
    simp [post,ready,updateFlag,run_ifBlank,run_seq,run_prim,Prim.apply,run_nop,Inline.layout,flag,admit,NumberKit.run_emitW]
theorem counts (always select : Bool) (Q L : ℕ) :
    (prep always Q L).pcount≤5*Q+L+8 ∧ (post select).pcount≤12 := by
  cases always <;> cases select <;> simp [prep,post,arm,updateFlag,pcount,pcount_frmN,DHM.pcount_emitW,Prog.nop] <;> omega
end Foundations.SigncryptionGateTape
