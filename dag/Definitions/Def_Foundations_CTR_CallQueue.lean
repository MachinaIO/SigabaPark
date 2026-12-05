import Definitions.Def_Foundations_Mode_FactorsP
import Definitions.Def_Foundations_CTR_PadLoop

/-! # Writing the successive PRF calls of counter mode

Tape 4 holds the reversed counter for the big-endian addition primitive and
tape 13 holds one. Each iteration emits a complete keyed call to tape 10.
-/
namespace Foundations.CTRPad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM

def emit (q : PRF.Params) (B : ℕ) : Prog 42 :=
  putW 7 (PRF.paramsWord q) ⨾ .prim (.copy 11 2) ⨾ .prim (.copy 8 4) ⨾
    CTRR.revN 9 8 q.inLen ⨾ frmL 12 B [7,11,9] ⨾ frmN 10 12 B ⨾ .prim (.carry addBit 4 13)

def queueP (q : PRF.Params) (B count : ℕ) := rep 10 (emit q B) count

theorem emit_shape (q : PRF.Params) (B : ℕ) : (emit q B).LoopFree ∧ (emit q B).CoinFree := by
  refine ⟨⟨loopFree_putW ..,trivial,trivial,CTRR.lf_revN ..,lf_frmL ..,lf_frmN ..,trivial⟩,?_⟩
  have a := coinFree_putW (7 : Fin 42) (PRF.paramsWord q)
  have b := CTRR.cf_revN 9 8 q.inLen
  have c := cf_frmL 12 B [7,11,9]; have d := cf_frmN (10 : Fin 42) 12 B
  simp only [Prog.CoinFree] at *; simp [emit,Prog.coinFreeB, *]

def clean (s : Store 42) := ∀ i ∈ ([7,8,9,11,12] : List (Fin 42)), s i = []

theorem emit_run (q : PRF.Params) (B : ℕ) (s : Store 42) (k x : List Bool) (j : ℕ)
    (hk : k.length=q.keyLen) (hB : CTRI.XBd q ≤ B)
    (h2 : s 2=k) (h4 : s 4=(CTR.ctrW q.inLen x j).reverse) (h13 : s 13=CTRR.oneW q.inLen)
    (hc : clean s) :
    run (emit q B) s = Function.update (Function.update s 10
      (s 10 ++ MultiTapeTM.frame (encodeTuple [PRF.paramsWord q,k,CTR.ctrW q.inLen x j]))) 4
        (CTR.ctrW q.inLen x (j+1)).reverse := by
  have h7 := hc 7 (by decide); have h8 := hc 8 (by decide); have h9 := hc 9 (by decide)
  have h11 := hc 11 (by decide); have h12 := hc 12 (by decide)
  have hl := CTRR.length_ctrW q.inLen x j
  have ht : ((CTR.ctrW q.inLen x j).reverse).length ≤ q.inLen := by simpa using hl.le
  unfold CTRI.XBd at hB
  simp only [emit,run_seq,run_putW,run_prim,Prim.apply,CTRR.run_revN (by decide : (9 : Fin 42) ≠ 8)]
  rw [run_frmL_full 12 B [7,11,9] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [Function.update_apply,h4,h2,h9,List.take_of_length_le ht,hl,hk] <;> omega)]
  rw [run_frmN (by decide) _ _ (by
    simp [clrL,Function.update_apply,h4,h2,h9,h12,List.take_of_length_le ht,PRFMAC.length_three,hk,hl]; omega)]
  funext i
  by_cases h : i=4
  · subst i; simp [Function.update_apply,clrL,h4,h13,CTRR.carry_ctrW]
  · by_cases a : i=10
    · subst i; simp [Function.update_apply,clrL,h4,h2,h9,h12,List.take_of_length_le ht]
    · simp [Function.update_apply,clrL,h,a]
      split_ifs <;> subst_vars <;> simp_all [List.drop_eq_nil_of_le ht]

def queue (q : PRF.Params) (k x : List Bool) (j count : ℕ) :=
  (List.range' j count).map fun t => encodeTuple [PRF.paramsWord q,k,CTR.ctrW q.inLen x t]

theorem queue_run (q : PRF.Params) (B count : ℕ) (s : Store 42) (k x : List Bool) (j : ℕ)
    (hk : k.length=q.keyLen) (hB : CTRI.XBd q ≤ B)
    (h2 : s 2=k) (h4 : s 4=(CTR.ctrW q.inLen x j).reverse) (h13 : s 13=CTRR.oneW q.inLen)
    (hc : clean s) :
    run (queueP q B count) s = Function.update (Function.update s 10
      (s 10 ++ encodeTuple (queue q k x j count))) 4 (CTR.ctrW q.inLen x (j+count)).reverse := by
  induction count generalizing j s with
  | zero => simp [queueP,rep,queue,encodeTuple_nil,← h4,Function.update_eq_self]
  | succ count ih =>
    change run (emit q B ⨾ queueP q B count) s = _
    rw [run_seq,emit_run _ _ _ _ _ _ hk hB h2 h4 h13 hc,ih _ (j+1)
      (by simp [Function.update_apply,h2]) (by simp) (by simp [Function.update_apply,h13]) (by
        intro i hi; have hb : i ≠ 4 := by rintro rfl; simp at hi
        have hd : i ≠ 10 := by rintro rfl; simp at hi
        simp [Function.update_apply,hb,hd,hc _ hi])]
    funext i
    by_cases a : i=4 <;> by_cases b : i=10 <;>
      simp [Function.update_apply,a,b,queue,List.range'_succ,encodeTuple_cons,List.append_assoc,Nat.add_right_comm] <;> congr 1 <;> omega

end Foundations.CTRPad
