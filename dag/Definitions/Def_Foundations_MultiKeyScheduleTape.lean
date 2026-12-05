import Definitions.Def_Foundations_NonceRoutePacket
import Definitions.Def_Foundations_MultiKeyProgramHybrid

/-! Theorem 5.1, p. 179. A two-bit instruction for each remaining query sends
the raw word to exactly one destination: the single-challenge host, the
left-message encryptor, or the right-message encryptor. Exhaustion disables
all three. An invalid query consumes its position just like a valid one. -/
namespace Foundations.MultiKeyScheduleTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def instructions (j i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (i=j) :: decide (j < i) :: instructions j (i+1) n

@[simp] theorem length_instructions (j i n : ℕ) : (instructions j i n).length=2*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [instructions,ih];omega

def select : Prog 42 := .ifBlank 1 (.prim (.clear 3))
  (.ifBit 1 (.prim (.copy 3 2))
    (.prim (.copy 6 1) ⨾ .prim (.tail 6) ⨾ .ifBit 6 (.prim (.copy 5 2)) (.prim (.copy 4 2))))

def code (N : ℕ) : Prog 42 := select ⨾ .prim (.tail 1) ⨾ .prim (.tail 1) ⨾ frmL 41 (width N) [3,4,5,1]

noncomputable def machine (N : ℕ) := parseM [1,2] (code N) (width N) (width N)

theorem lf (N : ℕ) : (code N).LoopFree := ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,trivial,trivial,lf_frmL ..⟩

theorem cf (N : ℕ) : (code N).CoinFree := by
  simp [code,select,CoinFree,coinFreeB,show (frmL 41 (width N) [3,4,5,1]).coinFreeB=true from cf_frmL ..]

def packet (q : W) (schedule : W) := encodeTuple [
  if schedule.headD false then q else [],
  if !schedule.isEmpty && !schedule.headD false && !schedule.tail.headD false then q else [],
  if !schedule.headD false && schedule.tail.headD false then q else [],schedule.tail.tail]

theorem run_word (N : ℕ) (s q : W) (hs : s.length≤N) (hq : q.length≤N) :
    (machine N).run (encodeTuple [s,q])=PMF.pure (packet q s) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf _) (cf _) _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (code N) _ 41 = _
  cases s with
  | nil =>
    simp only [code,select,run_seq,run_ifBlank,ld,updApp,Function.update_of_ne,Function.update_self,List.nil_append,if_pos rfl,run_prim]
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [Prim.apply,Function.update_apply,width])]
    simp [packet,Prim.apply,Function.update_apply,clrL]
  | cons b s =>
    rcases s with _|⟨c,s⟩ <;> cases b
    all_goals try cases c
    all_goals
      simp only [code,select,run_seq,run_ifBlank,run_ifBit,run_prim,ld,updApp,Prim.apply,Function.update_apply,
        List.nil_append,hd,List.headD_cons,List.headD_nil,List.tail_cons,reduceCtorEq,ite_false,ite_true]
      rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [width] at * <;> omega)]
      simp [packet,clrL,Function.update_apply]

theorem cost (N : ℕ) : (machine N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2] (lf _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [code,select,pcount,pcount_frmL,width];omega

end Foundations.MultiKeyScheduleTape
