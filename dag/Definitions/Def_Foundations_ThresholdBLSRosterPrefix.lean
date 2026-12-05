import Definitions.Def_Foundations_ThresholdBLSVictimTape
import Definitions.Def_Foundations_GlueP_Bounded

/-! Restrict a sampled public cap-sized roster to the length of the runtime selection bitmap. -/
namespace Foundations.ThresholdBLSRosterPrefix
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
abbrev W := List Bool
def step (w : ℕ) : Prog 42 := .ifBlank 1 (nop 41) (.prim (.tail 1) ⨾ moveN 41 2 w)
def scan (w : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step w ⨾ scan w n
def cap (n w : ℕ) := 2*n+2*(n*w)+2
noncomputable def machine (n w : ℕ) := parseM [1,2] (scan w n) (cap n w+1) (cap n w)

theorem exec (n w : ℕ) (bs : W) (data : W) (s : Store 42) (h₁ : s 1=bs) (h₂ : s 2=data)
    (hn : bs.length≤n) :
    run (scan w n) s 41=s 41++data.take (bs.length*w) := by
  induction n generalizing bs data s with
  | zero => have e : bs=[] := List.length_eq_zero_iff.mp (by omega)
            simp [e,scan]
  | succ n ih =>
    cases bs with
    | nil => simp [scan,step,run_seq,run_ifBlank,h₁,ih [] data s h₁ h₂ (by simp)]
    | cons b bs =>
      have len : bs.length≤n := by simpa using hn
      let t := run (step w) s
      have a : t 1=bs ∧ t 2=data.drop w ∧ t 41=s 41++data.take w := by
        simp [t,step,run_ifBlank,h₁,h₂,run_seq,run_prim,Prim.apply,run_moveN (by decide : (41:Fin 42)≠2)]
      rw [scan,run_seq,ih bs (data.drop w) t a.1 a.2.1 len,a.2.2]
      simp [Nat.add_mul,add_comm,List.append_assoc, ←List.take_add]

theorem flags (n w : ℕ) : (scan w n).LoopFree ∧ (scan w n).CoinFree ∧ (scan w n).pcount≤1+n*(2*w+8) := by
  have mf := NextBitHandler.moveFlags (41:Fin 42) 2 w
  have st : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤2*w+8 := by
    exact ⟨⟨trivial,trivial,mf.1⟩,by simpa [step,CoinFree,coinFreeB,nop] using coinFree_moveN (41:Fin 42) 2 w,by simp [step,pcount,nop,mf.2];omega⟩
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [scan,pcount,nop]⟩
  | succ n ih => exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
      simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩

theorem law (n w : ℕ) (bs data : W) (hb : bs.length≤n) (hd : data.length≤n*w) :
    (machine n w).run (encodeTuple [bs,data])=PMF.pure (data.take (bs.length*w)) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags n w).1 (flags n w).2.1 _ _ [bs,data] rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> unfold cap <;> omega)
    (by simp [GGM.length_encodeTuple',cap];omega)]
  exact congrArg PMF.pure (exec n w bs data _ rfl rfl hb)

theorem cost (n w : ℕ) :
    (machine n w).cost≤GGMHM.KM*(cap n w+2*(8*(cap n w+1)+2)+(1+n*(2*w+8))+2)^2 := by
  apply (cost_parseM_le _ (flags n w).1 _ _).trans
  have h := (flags n w).2.2
  gcongr <;> first | exact h | decide

end Foundations.ThresholdBLSRosterPrefix
