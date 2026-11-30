import Definitions.Def_Foundations_PKEHeaderEncRoutine
import Definitions.Def_Foundations_PKEHeaderDecReturn

/-! Route decryption requests after replay classification. Exact replays return
an empty reply, altered-header replays return the failure tag, and fresh
ciphertexts alone reach the host decryption port. -/
namespace Foundations.PKE.HeaderDecCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR
open HeaderDriver HeaderGate HeaderReplay
open AuthenticatedHeader (Log)

def clean : Prog 42 := .prim (.copy 2 31) ⨾ keepP [1,2]
def localP (fail : Bool) : Prog 42 := .prim (.clear 1) ⨾ (if fail then .prim (.cons 1 false) else nop 1) ⨾ clean
def freshP (Q C : ℕ) : Prog 42 :=
  frmN 36 17 Q ⨾ NumberKit.emitW 36 (List.replicate C true) ⨾ .prim (.copy 2 31) ⨾ keepP [2,19,36]

def choose (Q C : ℕ) : Prog 42 := .ifBlank 4 (localP false) (.ifBit 4 (freshP Q C) (localP true))

theorem local_law (fail : Bool) (s : Store 42) :
    (localP fail).run s=lv (if fail then [false] else []) (s 31) := by
  cases fail <;> funext i <;> by_cases a : i=1 <;> by_cases b : i=2 <;>
    simp [localP,clean,run_seq,run_keepP,run_nop,run_prim,Prim.apply,lv,a,b]

theorem fresh_law (Q C : ℕ) (s : Store 42) (hc : (s 17).length≤Q) (h36 : s 36=[]) :
    (freshP Q C).run s=HeaderEncCall.staged (s 31) (s 19) (s 17) C := by
  simp only [freshP,run_seq,run_prim,Prim.apply]
  rw [run_frmN (by decide) _ _ hc,NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  by_cases a : i=2 <;> by_cases b : i=19 <;> by_cases c : i=36 <;>
    simp_all [HeaderEncCall.staged,lv]

def start (N Q : ℕ) : Prog 42 :=
  readP N ⨾ .prim (.copy 31 2) ⨾ .prim (.copy 14 39) ⨾ rdN 17 14 16 (Q+1) ⨾ rdN 19 14 16 (Q+1) ⨾
  .prim (.copy 0 6) ⨾ .prim (.copy 1 39) ⨾ .prim (.copy 2 7) ⨾ .prim (.copy 3 17)

def pre (N Q C D T : ℕ) : Prog 42 := start N Q ⨾ check (2*C+2*D+3) T ⨾ choose Q C

theorem outside (N T : ℕ) (s : Store 42) (j : Fin 42) (hj : j=17 ∨ j=19 ∨ j=31 ∨ j=36) :
    (check N T).run s j=s j := by
  have far (z : Store 42) : (Prog.map ix (HybridRelay.lookup N T)).run z j=z j := by
    rw [run_map (HybridRelay.localReg_inj _),Function.extend_apply']
    rintro ⟨i,hi⟩
    have hi' : i.val+7=j.val := congrArg Fin.val hi
    have hj' : 17≤j.val := by rcases hj with rfl|rfl|rfl|rfl <;> decide
    omega
  have hj0 : j≠ix 0 := by rcases hj with rfl|rfl|rfl|rfl <;> decide
  have hj1 : j≠ix 1 := by rcases hj with rfl|rfl|rfl|rfl <;> decide
  have hj5 : j≠ix 5 := by rcases hj with rfl|rfl|rfl|rfl <;> decide
  have hj4 : j≠4 := by rcases hj with rfl|rfl|rfl|rfl <;> decide
  simp only [check,run_seq,run_ifBit,run_prim,Prim.apply]
  split <;> try split
  all_goals simp [far,hj0,hj1,hj5,hj4]

theorem pre_law (N Q C D T : ℕ) (pk c d : Word) (L : Log) (hN : (stateWord (pk,L)).length≤N)
    (hc : c.length≤Q) (hd : d.length≤Q) (hL : bounded D T C L) :
    (pre N Q C D T).run (HeaderGate.guarded (entry (c,d)) (stateWord (pk,L)) true) =
      if (c,d)∈L then lv [] (stateWord (pk,L)) else if c∈L.map Prod.fst then lv [false] (stateWord (pk,L))
      else HeaderEncCall.staged (stateWord (pk,L)) d c C := by
  let s := HeaderGate.guarded (entry (c,d)) (stateWord (pk,L)) true
  let v := (start N Q).run s
  let a := (check (2*C+2*D+3) T).run v
  have h0 : v 0=pairLog L ∧ v 1=entry (c,d) ∧ v 2=cipherLog L ∧ v 3=c ∧ v 17=c ∧ v 19=d ∧
      v 31=stateWord (pk,L) ∧ v 36=[] := by
    simp only [v,start,run_seq,run_prim,Prim.apply]
    rw [read_law N pk L s (by simp [s,HeaderGate.guarded,input,lv]) (by simp [s,HeaderGate.guarded,input,lv])
      (by simp [s,HeaderGate.guarded,input,lv]) (by simp [s,HeaderGate.guarded,input,lv])
      (by simp [s,HeaderGate.guarded,input,lv]) hN,
      run_rdN (o:=17) (x:=14) (d:=16) (by decide) (by decide) (by decide) c (encodeTuple [d]) _ _
       (by simp [loaded,s,HeaderGate.guarded,input,entry,encodeTuple_cons]) (by simp [loaded,s,HeaderGate.guarded,input,lv]) (by omega),
      run_rdN (o:=19) (x:=14) (d:=16) (by decide) (by decide) (by decide) d [] _ _
       (by simp [encodeTuple_cons,encodeTuple_nil]) (by simp [loaded,s,HeaderGate.guarded,input,lv]) (by omega)]
    simp [s,HeaderGate.guarded,input,loaded,lv]
  obtain ⟨h0,h1,h2,h3,h17,h19,h31,h36⟩ := h0
  have cc := HeaderReplay.law (2*C+2*D+3) T L c d v hL.1 (by
    intro z hz;obtain ⟨h1,h2⟩ := hL.2 z hz
    simp [entry,ElGamalR.length_encodeTuple];omega) h0 h1 h2 h3
  change a 4=classOf L c d at cc
  have h17' : a 17=c := (outside _ _ v 17 (by simp)).trans h17
  have h19' : a 19=d := (outside _ _ v 19 (by simp)).trans h19
  have h31' : a 31=stateWord (pk,L) := (outside _ _ v 31 (by simp)).trans h31
  have h36' : a 36=[] := (outside _ _ v 36 (by simp)).trans h36
  change (choose Q C).run a=_
  simp only [choose,run_ifBlank,run_ifBit,cc,classOf]
  by_cases h : (c,d)∈L <;> by_cases j : c∈L.map Prod.fst <;>
    simp [h,j,Tape.hd,local_law,fresh_law Q C a (h17' ▸ hc) h36',h17',h19',h31']

end Foundations.PKE.HeaderDecCall
