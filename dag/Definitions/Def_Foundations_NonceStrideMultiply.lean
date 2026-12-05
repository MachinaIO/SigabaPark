import Definitions.Def_Foundations_CW_Adder
import Definitions.Def_Foundations_NonceCounterWire

/-! Boneh–Shoup §5.5.2. Multiply a runtime nonce by the public stride using
one fixed-width addition per potential message block. -/
namespace Foundations.NonceStrideMultiply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing GGMHM GlueP

def mult (n : ℕ) : ℕ → Prog 42
  | 0 => putW 24 (toBits n 0)
  | L+1 => mult n L ⨾ CWA.addP n ⨾ .prim (.clear 24) ⨾ .prim (.copy 24 26) ⨾ .prim (.clear 26)

theorem flags (n L : ℕ) : (mult n L).LoopFree ∧ (mult n L).CoinFree := by
  induction L with
  | zero => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
  | succ L ih =>
    have ha := CWA.cf_addP n
    simp only [CoinFree] at ih ha ⊢
    simp [mult,LoopFree,coinFreeB,ih.1,ih.2,CWA.lf_addP,ha]

theorem count (n L : ℕ) : pcount (mult n L) = n+1+L*(10*n+17) := by
  induction L with
  | zero => simp [mult,pcount_putW,length_toBits]
  | succ L ih => simp only [mult,pcount,ih,CWA.pcount_addP];ring

theorem run_mult (n L : ℕ) (s : Store 42) (h26 : s 26=[]) (h30 : s 30=[]) (h31 : s 31=[])
    (h32 : s 32=[]) (h33 : s 33=[]) (hfit : L*val (s 25) < 2^n) :
    run (mult n L) s = Function.update s 24 (toBits n (L*val (s 25))) := by
  induction L with
  | zero => simp [mult,run_putW]
  | succ L ih =>
    have hprev : L*val (s 25) < 2^n := by rw [Nat.succ_mul] at hfit;omega
    simp only [mult,run_seq,ih hprev]
    rw [CWA.run_addP _ _ (by simpa using h30) (by simpa using h31) (by simpa using h32) (by simpa using h33)]
    have he : CarterWegman.addTag n (toBits n (L*val (s 25))) (s 25) = toBits n ((L+1)*val (s 25)) := by
      simp [CarterWegman.addTag,CarterWegman.wordVal_eq_val,val_toBits,Nat.mod_eq_of_lt hprev,Nat.succ_mul]
    funext i
    by_cases h : i=24 <;> by_cases j : i=26 <;>
      simp [run_prim,Prim.apply,Function.update_apply,h,j,h26,he]

def base (n L : ℕ) (x : List Bool) := toBits n (L*val x)

theorem index (x : List Bool) (n : ℕ) (h : x.length=n) :
    (BitString.equivFin n (PRF.wordFun n x) : ℕ) = val x := by
  rw [← CTRR.bitsVal_reverse_funWord,CWA.bitsVal_reverse]
  subst n
  rw [PRF.funWord_wordFun]

theorem address (n v L : ℕ) (x : List Bool) (hx : x.length=v) (hcap : 2^v*L ≤ 2^n) (j : Fin L) :
    (BitString.equivFin n (PRF.wordFun n (CTR.ctrW n (base n L x) j)) : ℕ) =
      (BitString.equivFin v (PRF.wordFun v x) : ℕ)*L+j := by
  have hval : val x < 2^v := (index x v hx) ▸ (BitString.equivFin v (PRF.wordFun v x)).isLt
  have hlt : val x*L+j < 2^n := calc
    _ < (val x+1)*L := by rw [Nat.succ_mul];omega
    _ ≤ 2^v*L := Nat.mul_le_mul_right _ hval
    _ ≤ _ := hcap
  have hf : L*val x < 2^n := by rw [Nat.mul_comm];omega
  rw [CTR.ctrW,PRF.wordFun_funWord,CTR.val_ctr,base,index _ n (length_toBits ..),index x v hx]
  rw [val_toBits,Nat.mod_eq_of_lt hf,Nat.mul_comm L (val x),Nat.mod_eq_of_lt hlt]

end Foundations.NonceStrideMultiply
