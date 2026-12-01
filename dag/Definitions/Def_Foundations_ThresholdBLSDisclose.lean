import Definitions.Def_Foundations_ThresholdBLSVictimPrefix
import Definitions.Def_Foundations_ThresholdBLSGroupTape

/-! Given a runtime bitmap and a packed array of framed shares, copy selected frames and insert an empty frame at every other position. -/
namespace Foundations.ThresholdBLSDisclose
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
abbrev W := List Bool
def step (w : ℕ) : Prog 42 := .prim (.pop 1 3) ⨾ moveN 4 2 w ⨾
    .ifBit 3 (moveN 41 4 w) (.prim (.clear 4) ⨾ emitW 41 [false])
def scan (w : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step w ⨾ scan w n
def cap (n w : ℕ) := 2*n+2*(n*w)+2
noncomputable def machine (n w : ℕ) := parseM [1,2] (scan w n) (cap n w+1) (cap n w)

theorem exec (w : ℕ) (rs : List (Bool × W)) (len : ∀ r∈rs,(MultiTapeTM.frame r.2).length=w)
    (s : Store 42) (bits : s 1=rs.map Prod.fst) (data : s 2=encodeTuple (rs.map Prod.snd)) (empty : s 4=[]) :
    run (scan w rs.length) s 41=s 41++encodeTuple (rs.map fun r => if r.1 then r.2 else []) := by
  induction rs generalizing s with
  | nil => simp [scan,encodeTuple_nil]
  | cons r rs ih =>
    obtain ⟨b,y⟩ := r
    have hy := len (b,y) (.head _)
    change s 1=b::rs.map Prod.fst at bits
    change s 2=MultiTapeTM.frame y++encodeTuple (rs.map Prod.snd) at data
    let a := run (step w) s
    have h : a 1=rs.map Prod.fst ∧ a 2=encodeTuple (rs.map Prod.snd) ∧ a 4=[] ∧
        a 41=s 41++MultiTapeTM.frame (if b then y else []) := by
      change (MultiTapeTM.frame y).length=w at hy
      cases b <;> simp [a,step,run_seq,run_prim,Prim.apply,run_ifBit,hd,bits,data,empty,run_emitW,
        run_moveN (by decide : (4:Fin 42)≠2),run_moveN (by decide : (41:Fin 42)≠4),←hy,show MultiTapeTM.frame ([] : W)=[false] from rfl]
    change run (scan w rs.length) a 41=_
    rw [ih (fun z hz => len z (.tail _ hz)) a h.1 h.2.1 h.2.2.1,h.2.2.2]
    simp [encodeTuple_cons,List.append_assoc]

theorem flags (w n : ℕ) : (scan w n).LoopFree ∧ (scan w n).CoinFree ∧ (scan w n).pcount≤1+n*(4*w+12) := by
  have a := NextBitHandler.moveFlags (4:Fin 42) 2 w
  have b := NextBitHandler.moveFlags (41:Fin 42) 4 w
  have st : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤4*w+12 := by
    exact ⟨⟨trivial,a.1,b.1,trivial,DHM.lf_emitW ..⟩,by
      simp only [step,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
      exact ⟨coinFree_moveN ..,coinFree_moveN ..,coinFree_emitW ..⟩,by simp [step,pcount,DHM.pcount_emitW,a.2,b.2];omega⟩
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [scan,pcount,nop]⟩
  | succ n ih => exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
      simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩

theorem law (w : ℕ) (rs : List (Bool × W)) (hw : ∀ r∈rs,r.2.length=w) :
    (machine rs.length (2*w+1)).run (encodeTuple [rs.map Prod.fst,encodeTuple (rs.map Prod.snd)])=
      PMF.pure (encodeTuple (rs.map fun r => if r.1 then r.2 else [])) := by
  have len := ThresholdBLSGroupTape.block_len w (rs.map Prod.snd)
    (by intro x hx;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx;exact hw _ hr)
  simp only [List.length_map] at len
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2.1 _ _ [_,_] rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> simp [cap,len] <;> omega)
    (by simp [GGM.length_encodeTuple',cap,len];omega)]
  exact congrArg PMF.pure (exec _ rs (by intro r hr;rw [MultiTapeTM.length_frame,hw r hr]) _ rfl rfl rfl)

theorem cost (n w : ℕ) :
    (machine n w).cost≤GGMHM.KM*(cap n w+2*(8*(cap n w+1)+2)+(1+n*(4*w+12))+2)^2 := by
  apply (cost_parseM_le _ (flags w n).1 _ _).trans
  have h := (flags w n).2.2
  gcongr <;> first | exact h | decide

end Foundations.ThresholdBLSDisclose
