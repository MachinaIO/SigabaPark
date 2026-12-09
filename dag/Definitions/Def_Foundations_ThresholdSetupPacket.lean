import Definitions.Def_Foundations_ThresholdSubsetTape
import Definitions.Def_Foundations_ThresholdFixedHosts

/-! # Compiled setup packet after the corruption-set scan -/
namespace Foundations.ThresholdSetupPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP EtMR GGMHM ElGamalM
open GenericThresholdSig (Word)
open ThresholdSubsetTape (registers)
abbrev table (q a s : Word) : Store 42 := Inline.layout (m:=39) q a s

def fresh (pk : Word) := true::pk
def installed (pk q : Word) := false::encodeTuple [pk,q]

/-- Install the accepted set, then form the response from the two public-key copies and the gathered shares. -/
def installP (B : ℕ) : Prog 42 :=
  .prim (.tail 2) ⨾ .prim (.copy 3 2) ⨾ .prim (.copy 4 0) ⨾ .prim (.copy 5 2) ⨾ .prim (.copy 6 2) ⨾
    .prim (.clear 2) ⨾ frmL 2 B [3,4] ⨾ .prim (.cons 2 false) ⨾ frmL 1 B [5,6,26]

def cleanup : Prog 42 := clrs [20,21,26,27,30,31]
def finish (B t : ℕ) : Prog 42 :=
  putW 30 (unary t) ⨾ .prim (.eq 21 30 31) ⨾
    .ifBlank 20 (.ifBit 31 (.ifBlank 27 (installP B) (.prim (.clear 2))) (Prog.nop 20)) (Prog.nop 20) ⨾ cleanup

def outcome (q pk rest : Word) (k t : ℕ) (shares mark : Word) : Word × Word :=
  if rest=[] ∧ k=t then
    if mark=[] then (encodeTuple [pk,pk,shares],installed pk q) else ([],[])
  else ([],fresh pk)

theorem install_run (B : ℕ) (s : Store 42) (q pk shares : Word)
    (hq : s 0=q) (hr : s 1=[]) (hp : s 2=fresh pk) (hs : s 26=shares)
    (lq : q.length≤B) (lp : pk.length≤B) (ls : shares.length≤B) :
    run (installP B) s =
      Function.update (Function.update (clrL s [3,4,5,6,26]) 1 (encodeTuple [pk,pk,shares])) 2 (installed pk q) := by
  simp only [installP,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 2 B [3,4] _ (by decide) (by decide) (by intro a ha;simp only [List.mem_cons,List.not_mem_nil,or_false] at ha;rcases ha with rfl|rfl <;> simp [fresh,hp,hq,lp,lq])]
  rw [run_frmL_full 1 B [5,6,26] _ (by decide) (by decide) (by intro a ha;simp only [List.mem_cons,List.not_mem_nil,or_false] at ha;rcases ha with rfl|rfl|rfl <;> simp [clrL,hp,fresh,hs,lp,ls])]
  funext i
  fin_cases i <;> simp [clrL,installed,fresh,hr,hp,hq,hs,encodeTuple_cons]

theorem clean_run (q ans st : Word) (s : Store 42)
    (h : ∀ i, i ∉ ([20,21,26,27,30,31] : List (Fin 42)) → s i=table q ans st i) :
    run cleanup s=table q ans st := by
  funext i
  rw [cleanup,run_clrs]
  split
  · next tmp => simp only [List.mem_cons,List.not_mem_nil,or_false] at tmp; rcases tmp with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · exact h _ (by assumption)

theorem finish_run (B t : ℕ) (q pk w : Word) (k : ℕ) (shares mark : Word)
    (lq : q.length≤B) (lp : pk.length≤B) (ls : shares.length≤B) :
    run (finish B t) (registers (table q [] (fresh pk)) w k shares mark) =
      table q (outcome q pk w k t shares mark).1 (outcome q pk w k t shares mark).2 := by
  let s := registers (table q [] (fresh pk)) w k shares mark
  let u := Function.update (Function.update s 30 (unary t)) 31 [decide (unary k=unary t)]
  have e : (unary k=unary t) ↔ k=t := by simp [unary]
  simp only [finish,run_seq,run_putW,run_prim,Prim.apply,run_ifBlank,run_ifBit]
  by_cases hw : w=[] <;> by_cases hk : k=t <;> by_cases hm : mark=[] <;>
    simp [registers,GenericThresholdSig.IndexScan.state,hw,hk,hm,outcome,e,hd,run_nop,run_prim,Prim.apply] <;>
    apply clean_run
  all_goals intro i hi
  all_goals first
    | (rw [install_run B _ q pk shares (by rfl) (by rfl) (by rfl) (by rfl) lq lp ls])
    | skip
  all_goals fin_cases i <;> simp_all [table,Inline.layout,clrL,Function.update_apply,installed,fresh]

end Foundations.ThresholdSetupPacket
