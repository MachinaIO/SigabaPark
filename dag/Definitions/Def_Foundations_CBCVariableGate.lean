import Definitions.Def_Foundations_CBCOracleTagTape

/-! # Alignment and length guard for variable-block-count CBC oracle queries -/
namespace Foundations.CBCVariableGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR GlueP GGMHM
open CBCOracleTagTape (W start reject valid invalid)
def finish (n i : ℕ) : Prog 42 := if n ∣ i then valid n else invalid
def scan (n : ℕ) : ℕ → ℕ → Prog 42
  | i,0 => .ifBlank 39 (finish n i) invalid
  | i,k+1 => .ifBlank 39 (finish n i) (.prim (.tail 39) ⨾ scan n (i+1) k)
def init (n cap : ℕ) : Prog 42 := .prim (.copy 31 39) ⨾ scan n 0 cap
def admits (n L m : ℕ) : Prop := m≤n*L ∧ n∣m
instance (n L m : ℕ) : Decidable (admits n L m) := inferInstanceAs (Decidable (m≤n*L ∧ n∣m))

theorem flags (n cap : ℕ) : (init n cap).LoopFree ∧ (init n cap).CoinFree := by
  have a : (valid n).LoopFree ∧ (valid n).CoinFree :=
    ⟨⟨trivial,loopFree_putW ..,lf_keepP ..⟩,cf_seq2 rfl (cf_seq2 (coinFree_putW ..) (cf_keepP ..))⟩
  have b : invalid.LoopFree ∧ invalid.CoinFree := ⟨lf_keepP ..,cf_keepP ..⟩
  have f (i) : (finish n i).LoopFree ∧ (finish n i).CoinFree := by unfold finish;split <;> assumption
  have go (i) : (scan n i cap).LoopFree ∧ (scan n i cap).CoinFree := by
    induction cap generalizing i with
    | zero => exact ⟨⟨(f i).1,b.1⟩,cf_ifBlank' (f i).2 b.2⟩
    | succ cap ih => exact ⟨⟨(f i).1,trivial,(ih _).1⟩,cf_ifBlank' (f i).2 (cf_seq2 rfl (ih _).2)⟩
  exact ⟨⟨trivial,(go 0).1⟩,cf_seq2 rfl (go 0).2⟩

theorem walk (n cap i : ℕ) (s : Store 42) (hs : s 2=[true]) :
    (scan n i cap).run s=if (s 39).length≤cap ∧ n∣i+(s 39).length then start n (s 31) else reject := by
  have yes (v : Store 42) (h : v 2=[true]) : (valid n).run v=start n (v 31) := by
    funext j
    simp only [valid,run_seq,run_prim,Prim.apply,run_putW,CBCOracleTagTape.keep,run_keepP,start,CBCR.VR_apply]
    split_ifs <;> simp_all [Function.update_apply,CBCR.VR_apply]
  have no (v : Store 42) (h : v 2=[true]) : invalid.run v=reject := by
    funext j
    simp only [invalid,CBCOracleTagTape.keep,run_keepP,reject,CBCR.VR_apply,List.mem_cons,List.not_mem_nil,or_false]
    split_ifs <;> simp_all
  have done_ (v : Store 42) (h : v 2=[true]) (j : ℕ) :
      (finish n j).run v=if n∣j then start n (v 31) else reject := by unfold finish;split <;> simp_all
  induction cap generalizing i s with
  | zero =>
    rw [scan,run_ifBlank];split
    · next h => simp [h,done_ s hs]
    · next h => simp [h,no s hs,List.length_eq_zero_iff]
  | succ cap ih =>
    rw [scan,run_ifBlank];split
    · next h => simp [h,done_ s hs]
    · next h =>
      rw [run_seq,run_prim,ih _ _ (by simpa [Prim.apply] using hs)]
      have pos := List.length_pos_iff.mpr h
      simp only [Prim.apply,Function.update_self,Function.update_of_ne (by decide : (31:Fin 42)≠39),List.length_tail]
      rw [show i+1+((s 39).length-1)=i+(s 39).length by omega]
      simp only [show (s 39).length-1≤cap ↔ (s 39).length≤cap+1 by omega]

theorem run_init (p : Cipher.Params) (n L : ℕ) (q : W) (hl : n*L≤EtMR.Lq p.msgLens) :
    (init n (n*L)).run (CTRR.W1 p q)=if admits n L q.length then start n q else reject := by
  rw [init,run_seq,run_prim,walk _ _ _ _ (by simp [Prim.apply,CTRR.W1,lv])]
  simp only [Prim.apply,Function.update_self,Function.update_of_ne (by decide : (39:Fin 42)≠31),Nat.zero_add]
  change (if (q.take _).length≤n*L ∧ n∣(q.take _).length then start n (q.take _) else reject)=_
  by_cases h : q.length≤n*L
  · rw [List.take_of_length_le (by omega)];rfl
  · have a : ¬admits n L q.length := fun j => h j.1
    rw [if_neg a,if_neg (by simp [List.length_take];omega)]

end Foundations.CBCVariableGate
