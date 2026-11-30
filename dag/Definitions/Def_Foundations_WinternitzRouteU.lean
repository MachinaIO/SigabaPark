import Definitions.Def_Foundations_WinternitzPrepU
import Definitions.Def_Foundations_WinternitzPostU

/-! # Routing bounded Winternitz oracle queries to the supplied encoder -/
namespace Foundations.WinternitzRouteU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def tag (p : Params) (o : Fin 2) (q : List Bool) : List Bool :=
  if o=1 then (if q=[] then [false] else []) else if q.length=p.msgLen then [true] else []
def msg (p : Params) (o : Fin 2) (q : List Bool) :=
  if o≠1 ∧ q.length=p.msgLen then q else unary p.msgLen

def B (p : Params) := 20*(p.msgLen+stLenW p+1)
def front (p : Params) (o : Fin 2) : Prog 42 :=
  (if o=1 then
    .ifBlank 1 (putW 3 [false]) (Prog.nop 3) ⨾ putW 1 (unary p.msgLen)
   else
    .prim (.copy 30 1) ⨾ LamportCanonU.test (List.replicate p.msgLen none) ⨾
    .ifBlank 41 (putW 1 (unary p.msgLen)) (putW 3 [true])) ⨾
  .prim (.clear 41) ⨾ frmL 41 (B p) [1,2,3]

theorem lf (p : Params) (o : Fin 2) : (front p o).LoopFree := by
  refine ⟨?_,trivial,lf_frmL ..⟩
  split
  · exact ⟨⟨loopFree_putW ..,trivial⟩,loopFree_putW ..⟩
  · exact ⟨trivial,LamportCanonU.lf_test _,loopFree_putW ..,loopFree_putW ..⟩
theorem cf (p : Params) (o : Fin 2) : (front p o).CoinFree := by
  have a := coinFree_putW (1 : Fin 42) (unary p.msgLen)
  have b := coinFree_putW (3 : Fin 42) [false]
  have c := coinFree_putW (3 : Fin 42) [true]
  have d := cf_frmL 41 (B p) [1,2,3]
  have e := LamportCanonU.cf_test (List.replicate p.msgLen none)
  simp only [CoinFree] at *
  by_cases h : o=1 <;> simp [front,h,Prog.nop,coinFreeB,a,b,c,d,e]

noncomputable def machine (p : Params) (o : Fin 2) := parseM [1,2] (front p o) (B p+1) (B p)
theorem run_front (p : Params) (o : Fin 2) (q es : List Bool) (hq : q.length≤p.msgLen+1) (hs : es.length ≤ stLenW p) :
    (machine p o).run (encodeTuple [q,es])=PMF.pure (encodeTuple [msg p o q,es,tag p o q]) := by
  let ws := [q,es]
  let s := ld ([1,2] : List (Fin 42)) ws
  have hh : (encodeTuple ws).length≤B p := by simp [ws,PRFMAC.length_two,B];omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf p o) (cf p o) _ _ ws rfl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hh)) hh]
  let route := if o=1 then
      ((.ifBlank 1 (putW 3 [false]) (Prog.nop 3) : Prog 42) ⨾ putW 1 (unary p.msgLen))
    else .prim (.copy 30 1) ⨾ LamportCanonU.test (List.replicate p.msgLen none) ⨾
      .ifBlank 41 (putW 1 (unary p.msgLen)) (putW 3 [true])
  let u := run route s
  have hr : u 1=msg p o q ∧ u 2=es ∧ u 3=tag p o q := by
    by_cases ho : o=1
    · by_cases he : q=[] <;> simp [u,route,ho,he,s,ws,ld,updApp,run_seq,run_ifBlank,run_putW,run_nop,msg,tag]
    · let sc := Function.update s 30 q
      let st := run (LamportCanonU.test (List.replicate p.msgLen none)) sc
      have ht := LamportCanonU.test_correct (List.replicate p.msgLen none) sc
      have other (i : Fin 42) (h₁ : i≠30) (h₂ : i≠41) : st i=s i := by
        simpa [st,sc,h₁] using LamportPostU.other (List.replicate p.msgLen none) sc i h₁ h₂
      have eq : u=run (.ifBlank 41 (putW 1 (unary p.msgLen)) (putW 3 [true])) st := by
        simp [u,route,ho,st,sc,s,ws,ld,updApp,run_seq,run_prim,Prim.apply]
      rw [eq]
      by_cases hm : q.length=p.msgLen
      · have hv : st 41=[true] := ht.1.mpr ((LamportCanonU.wild ..).mpr hm)
        simp (disch := decide) [run_ifBlank,hv,run_putW,other,msg,tag,hm,ho,s,ws,ld,updApp]
      · have hv : st 41=[] := ht.2.mpr (fun h => hm ((LamportCanonU.wild ..).mp h))
        simp (disch := decide) [run_ifBlank,hv,run_putW,other,msg,tag,hm,ho,s,ws,ld,updApp]
  have hm : (msg p o q).length=p.msgLen := by unfold msg;split <;> simp_all [unary]
  have ht : (tag p o q).length≤1 := by unfold tag;split_ifs <;> simp
  change PMF.pure (run (route ⨾ _) s 41)=_
  rw [run_seq];change PMF.pure (run (.prim (.clear 41) ⨾ _) u 41)=_
  rw [run_seq,run_prim,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,hr.1,hr.2.1,hr.2.2,B,hm] <;> omega)]
  simp [Prim.apply,hr.1,hr.2.1,hr.2.2]

def factor (p : Params) := KM*(B p+2*(8*(B p+1)+2)+
  (2*p.msgLen+5*p.msgLen+16+(3*(5*B p+2)+1))+2)^2
theorem cost (p : Params) (o : Fin 2) : (machine p o).cost ≤ factor p := by
  have h := LamportCanonU.count_test (List.replicate p.msgLen none)
  rw [List.length_replicate] at h
  apply (cost_parseM_le _ (lf p o) _ _).trans
  unfold factor
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  by_cases ho : o=1 <;> simp [front,ho,Prog.nop,pcount,pcount_putW,pcount_frmL,length_unary] <;> omega

end Foundations.WinternitzRouteU
