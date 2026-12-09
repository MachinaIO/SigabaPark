import Definitions.Def_Foundations_ThresholdBLSRosterPrefix

/-! Replace selected public keys or leaked scalars and truncate the roster in one pass. The number of parties and the victim bitmap are private runtime inputs. -/
namespace Foundations.ThresholdBLSVictimPrefix
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
abbrev W := List Bool
def step (w : ℕ) : Prog 42 := .ifBlank 1 (nop 41) (
  .prim (.pop 1 4) ⨾ moveN 5 3 w ⨾ .ifBit 4 (.prim (.copy 5 2)) (nop 5) ⨾ moveN 41 5 w)
def scan (w : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step w ⨾ scan w n
def cap (n w : ℕ) := 2*n+2*w+2*(n*w)+3
noncomputable def machine (n w : ℕ) := parseM [1,2,3] (scan w n) (cap n w+1) (cap n w)

def result (w : ℕ) (x : W) : W → W → W
  | [],_ => []
  | b::bs,data => (if b then x else data.take w) ++ result w x bs (data.drop w)

theorem exec (n w : ℕ) (bs x data : W) (s : Store 42) (h₁ : s 1=bs) (h₂ : s 2=x) (h₃ : s 3=data)
    (empty : s 5=[]) (hx : x.length=w) (hn : bs.length≤n) :
    run (scan w n) s 41=s 41++result w x bs data := by
  induction n generalizing bs data s with
  | zero => have e : bs=[] := List.length_eq_zero_iff.mp (by omega)
            simp [scan,e,result]
  | succ n ih =>
    cases bs with
    | nil => simp [scan,step,h₁,run_seq,run_ifBlank,ih [] data s h₁ h₂ h₃ empty (by simp),result]
    | cons b bs =>
      let t := run (step w) s
      have ht : t 1=bs ∧ t 2=x ∧ t 3=data.drop w ∧ t 5=[] ∧ t 41=s 41++(if b then x else data.take w) := by
        cases b <;> simp [t,step,run_ifBlank,h₁,run_seq,run_ifBit,run_prim,Prim.apply,hd,h₂,h₃,empty,
          run_moveN (by decide : (5:Fin 42)≠3),run_moveN (by decide : (41:Fin 42)≠5),hx,
          List.take_of_length_le (show (data.take w).length≤w from List.length_take_le ..),
          List.drop_eq_nil_of_le (show (data.take w).length≤w from List.length_take_le ..)]
      change run (scan w n) t 41=_
      rw [ih bs (data.drop w) t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 (by simpa using hn),ht.2.2.2.2]
      simp [result,List.append_assoc]

theorem flags (n w : ℕ) : (scan w n).LoopFree ∧ (scan w n).CoinFree ∧ (scan w n).pcount≤1+n*(4*w+12) := by
  have a := NextBitHandler.moveFlags (5:Fin 42) 3 w
  have b := NextBitHandler.moveFlags (41:Fin 42) 5 w
  have st : (step w).LoopFree ∧ (step w).CoinFree ∧ (step w).pcount≤4*w+12 := by
    exact ⟨⟨trivial,trivial,a.1,⟨trivial,trivial⟩,b.1⟩,by
      simp [step,CoinFree,coinFreeB,nop,show (moveN (5:Fin 42) 3 w).coinFreeB=true from coinFree_moveN ..,
        show (moveN (41:Fin 42) 5 w).coinFreeB=true from coinFree_moveN ..],by simp [step,pcount,nop,a.2,b.2];omega⟩
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [scan,pcount,nop]⟩
  | succ n ih => exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
      simp only [scan,pcount,Nat.add_mul,one_mul];omega⟩

theorem law (n w : ℕ) (bs x data : W) (hx : x.length=w) (hb : bs.length≤n) (hd : data.length≤n*w) :
    (machine n w).run (encodeTuple [bs,x,data])=PMF.pure (result w x bs data) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags n w).1 (flags n w).2.1 _ _ [bs,x,data] rfl
    (by intro y hy;simp at hy;rcases hy with rfl|rfl|rfl <;> unfold cap <;> omega)
    (by simp [GGM.length_encodeTuple',cap];omega)]
  exact congrArg PMF.pure (exec n w bs x data _ rfl rfl rfl rfl hx hb)

theorem cost (n w : ℕ) :
    (machine n w).cost≤GGMHM.KM*(cap n w+3*(8*(cap n w+1)+2)+(1+n*(4*w+12))+2)^2 := by
  apply (cost_parseM_le _ (flags n w).1 _ _).trans
  have h := (flags n w).2.2
  gcongr <;> first | exact h | decide

end Foundations.ThresholdBLSVictimPrefix
