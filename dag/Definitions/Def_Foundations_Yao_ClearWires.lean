import Definitions.Def_Foundations_Yao_GateRoute
import Definitions.Def_Foundations_Yao_GarbleCoins

/-! Clear circuit evaluation for the active-wire values in the hybrid.
A framed bank of single-bit words always begins with the constant-true wire. -/
namespace Foundations.Yao.ClearWires
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Garbling ElGamalM GlueP GGMHM

def bank (bs : List Bool) := encodeTuple (bs.map fun b => [b])

def addBit (b : Bool) : Prog 42 := NumberKit.emitW 8 (MultiTapeTM.frame [b])
def nand : Prog 42 := .ifBit 3 (.ifBit 4 (addBit false) (addBit true)) (addBit true)

def push (n W : ℕ) : Prog 42 := GateRoute.gate n W ⨾ nand

theorem bank_append (bs : List Bool) (b : Bool) :
    bank (bs++[b]) = bank bs ++ MultiTapeTM.frame [b] := by
  induction bs with
  | nil => simp [bank,encodeTuple_single,encodeTuple_nil]
  | cons a bs ih => simpa [bank,encodeTuple_cons,List.append_assoc] using (congrArg (MultiTapeTM.frame [a] ++ ·) ih)

theorem run_nand (s : Store 42) (a b : Bool) (h3 : s 3 = [a]) (h4 : s 4 = [b]) :
    run nand s = Function.update s 8 (s 8 ++ MultiTapeTM.frame [!(a && b)]) := by
  cases a <;> cases b <;> simp [nand,run_ifBit,h3,h4,addBit,NumberKit.run_emitW]

def regs (tail : GateList) (bs : List Bool) (u v : List Bool) (s : Store 42) :=
  Function.update (Function.update (Function.update (Function.update s (1 : Fin 42) (encGates tail))
    3 u) 4 v) 8 (bank bs)

def clean (s : Store 42) := s 5 = [] ∧ s 6 = [] ∧ s 7 = [] ∧ s 9 = [] ∧ s 10 = [] ∧ s 12 = []

theorem read_bit (bs : List Bool) (n j i : ℕ) (hlen : bs.length = n+1+j) (h0 : bs[0]? = some true) :
    (bs.map fun b => [b]).getD (rd n j i) [] = [bs.getD i true] := by
  by_cases hi : i < bs.length
  · have h := List.getElem?_eq_getElem hi
    simp [rd,← hlen,hi,List.getD_eq_getElem?_getD,h]
  · simp [rd,← hlen,hi,List.getD_eq_getElem?_getD,h0,List.getElem?_eq_none (by omega : bs.length ≤ i)]

theorem run_push (n W j : ℕ) (g : ℕ × ℕ) (gs : GateList) (ws : List Bool)
    (s : Store 42) (ha : g.1 ≤ W) (hb : g.2 ≤ W) (hlen : ws.length = n+1+j)
    (h0 : ws[0]? = some true) (h8 : s 8 = bank ws) (h1 : s 1 = encGates (g::gs)) (hc : clean s) :
    run (push 1 W) s = regs gs (estep (ws,true) g).1 [ws.getD g.1 true] [ws.getD g.2 true] s := by
  rcases hc with ⟨h5,h6,h7,h9,h10,h12⟩
  rw [push,run_seq,GateRoute.run_gate 1 W n j g gs (ws.map fun b => [b]) s ha hb
    (by intro w hw; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; rfl) (by simpa using hlen)
    h8 h1 h5 h6 h7 h9 h10 h12,read_bit _ _ _ _ hlen h0,read_bit _ _ _ _ hlen h0,
    run_nand _ (ws.getD g.1 true) (ws.getD g.2 true) (by simp) (by simp)]
  simp [regs,estep,bank_append,h8]

def steps (W : ℕ) (g : ℕ) := iter (0 : Fin 42) (push 1 W) g

theorem run_steps (n W : ℕ) (gs : GateList) (ws : List Bool) (j : ℕ) (s : Store 42)
    (hg : ∀ g ∈ gs, g.1 ≤ W ∧ g.2 ≤ W) (hlen : ws.length = n+1+j) (h0 : ws[0]? = some true)
    (h8 : s 8 = bank ws) (h1 : s 1 = encGates gs) (hc : clean s) (last : Bool) :
    run (steps W gs.length) s 8 = bank (gs.foldl estep (ws,last)).1 := by
  induction gs generalizing ws j s last with
  | nil => simpa [steps,iter] using h8
  | cons g gs ih =>
    have h := hg g (by simp)
    change run ((push 1 W) ⨾ steps W gs.length) s 8 = _
    rw [run_seq,run_push n W j g gs ws s h.1 h.2 hlen h0 h8 h1 hc]
    apply ih (j := j+1)
    · intro g' hg'; exact hg g' (by simp [hg'])
    · simp [estep,hlen,Nat.add_assoc]
    · have hw : 0 < ws.length := by omega
      simpa [estep,List.getElem?_append,hw] using h0
    · simp [regs,estep]
    · simp [regs]
    · simpa [clean,regs] using hc

theorem lf_push (W : ℕ) : (push 1 W).LoopFree := by
  exact ⟨GateRoute.lf_gate ..,⟨DHM.lf_emitW ..,DHM.lf_emitW ..⟩,DHM.lf_emitW ..⟩

theorem cf_push (W : ℕ) : (push 1 W).CoinFree := by
  have h := GateRoute.cf_gate 1 W
  have h0 := NumberKit.coinFree_emitW (8 : Fin 42) (MultiTapeTM.frame [false])
  have h1 := NumberKit.coinFree_emitW (8 : Fin 42) (MultiTapeTM.frame [true])
  simp_all [push,nand,addBit,Prog.CoinFree,coinFreeB]

theorem count_steps (W g : ℕ) : pcount (steps W g) =
    g*((8*(3*W+2)+2)+(8*(W+1)+2)+2*(W*(2*1+5)+3*1+8)+7+14)+1 := by
  simp [steps,pcount_iter,push,nand,addBit,pcount,GateRoute.count_gate,DHM.pcount_emitW,MultiTapeTM.length_frame]
  <;> ring

end Foundations.Yao.ClearWires
