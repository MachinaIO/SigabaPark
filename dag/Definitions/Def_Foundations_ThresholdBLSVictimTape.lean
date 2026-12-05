import Definitions.Def_Foundations_ThresholdBLSMaskChoice
import Definitions.Def_Foundations_NextBitForward

/-! Replace every marked roster slot by one runtime word while retaining the other independent entries. -/
namespace Foundations.ThresholdBLSVictimTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib NumberKit
abbrev W := List Bool

def step (w : ℕ) : Prog 20 := .prim (.pop 3 2) ⨾ moveN 4 0 w ⨾
  .ifBit 2 (.prim (.copy 4 5)) (nop 4) ⨾ moveN 1 4 w
def scan (w : ℕ) : ℕ → Prog 20
  | 0 => nop 1
  | n+1 => step w ⨾ scan w n
def program (w n : ℕ) := moveN (5 : Fin 20) 0 w ⨾ moveN 3 0 n ⨾ scan w n
noncomputable def machine (w n : ℕ) := (program w n).toMachine 0 1 (w+n+n*w)

def flags (xs : List (Bool × W)) := xs.map Prod.fst
def words (xs : List (Bool × W)) := (xs.map Prod.snd).flatten
def overwrite (x : W) (xs : List (Bool × W)) := (xs.map (fun r => if r.1 then x else r.2)).flatten

theorem scan_law (w : ℕ) (x : W) (hx : x.length=w) (xs : List (Bool × W))
    (hw : ∀ r∈xs,r.2.length=w) (s : Store 20)
    (hin : s 0=words xs) (hm : s 3=flags xs) (ht : s 4=[]) (hx' : s 5=x) :
    run (scan w xs.length) s 1=s 1++overwrite x xs := by
  induction xs generalizing s with
  | nil => simp [scan,overwrite]
  | cons r rs ih =>
    rcases r with ⟨b,y⟩
    have hy : y.length=w := hw _ (.head _)
    have i0 : s 0=y++words rs := hin
    have i3 : s 3=b::flags rs := hm
    let t := run (step w) s
    have h : t 0=words rs ∧ t 3=flags rs ∧ t 4=[] ∧ t 5=x ∧ t 1=s 1++(if b then x else y) := by
      cases b <;> simp [t,step,run_seq,run_prim,Prim.apply,run_ifBit,hd,i0,i3,ht,hx',
        run_moveN (by decide : (4:Fin 20)≠0),run_moveN (by decide : (1:Fin 20)≠4),←hy,
        show y.length=x.length from hy.trans hx.symm]
    change run (scan w rs.length) t 1=_
    rw [ih (fun _ hr => hw _ (.tail _ hr)) t h.1 h.2.1 h.2.2.1 h.2.2.2.1,h.2.2.2.2]
    simp [overwrite,List.append_assoc]

theorem bounds (w n : ℕ) : (program w n).LoopFree ∧ (program w n).CoinFree ∧
    (program w n).pcount≤4*w+2*n+4+n*(4*w+10) := by
  have hm := NextBitHandler.moveFlags (4:Fin 20) 0 w
  have hn := NextBitHandler.moveFlags (1:Fin 20) 4 w
  have st : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤4*w+10 := by
    refine ⟨⟨trivial,hm.1,⟨trivial,trivial⟩,hn.1⟩,?_,?_⟩
    · simp [step,CoinFree,coinFreeB,show (moveN (4:Fin 20) 0 w).coinFreeB=true from coinFree_moveN ..,
        show (moveN (1:Fin 20) 4 w).coinFreeB=true from coinFree_moveN ..,nop]
    · simp [step,pcount,nop,hm.2,hn.2];omega
  have sc : ∀ j,(scan w j).LoopFree ∧ (scan w j).CoinFree ∧ (scan w j).pcount≤j*(4*w+10)+1 := by
    intro j
    induction j with
    | zero => exact ⟨trivial,rfl,by simp [scan,nop,pcount]⟩
    | succ j ih =>
      exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
        simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩
  have a := NextBitHandler.moveFlags (5:Fin 20) 0 w
  have b := NextBitHandler.moveFlags (3:Fin 20) 0 n
  refine ⟨⟨a.1,b.1,(sc n).1⟩,?_,?_⟩
  · simpa [program,CoinFree,coinFreeB] using And.intro (coinFree_moveN (5:Fin 20) 0 w) (And.intro (coinFree_moveN (3:Fin 20) 0 n) (sc n).2.1)
  ·
    have := (sc n).2.2
    simp only [program,pcount,a.2,b.2];omega

theorem law (w : ℕ) (x : W) (hx : x.length=w) (xs : List (Bool × W)) (hw : ∀ r∈xs,r.2.length=w) :
    (machine w xs.length).run (x++flags xs++words xs)=PMF.pure (overwrite x xs) := by
  have hm : (flags xs).length=xs.length := by simp [flags]
  have hl : (words xs).length=xs.length*w := by
    induction xs with
    | nil => simp [words]
    | cons r rs ih =>
      change (r.2++words rs).length=(rs.length+1)*w
      rw [List.length_append,hw _ (.head _),ih (fun _ hr => hw _ (.tail _ hr)) (by simp [flags])]
      simp [Nat.add_mul,add_comm]
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ (bounds ..).1) _ _ _ _ (by simp [hx,hm,hl,Nat.add_assoc]),
    law_eq_run_of_coinFree _ (bounds ..).2.1,PMF.pure_map]
  apply congrArg PMF.pure
  simp only [program,run_seq,run_moveN (by decide : (5:Fin 20)≠0),run_moveN (by decide : (3:Fin 20)≠0)]
  rw [scan_law w x hx xs hw]
  all_goals simp [inputStore,List.append_assoc,←hx,←hm]

theorem cost (w n : ℕ) : (machine w n).cost≤1000000000000000000*
    ((w+n+n*w)+(4*w+2*n+4+n*(4*w+10))+10)^3 :=
  PrimeShamirTape.compiled (SubsetSumVerifyTape.loopFits (bounds w n).1 (bounds w n).2.2) _ _

end Foundations.ThresholdBLSVictimTape
