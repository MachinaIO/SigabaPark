import Definitions.Def_Foundations_NonceStrideGame
import Definitions.Def_Foundations_CTR_RedFinal

namespace Foundations.NonceStrideChallengerTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP
open ElGamalM EtMM EtMR CTRR SigabaNeo.Lattices.Algo

def params (v L m : ℕ) : Cipher.Params := ⟨0,0,{v+L*m}⟩
def dummy (L m : ℕ) := List.replicate (L*m) false

def init (n v L m : ℕ) : Prog 42 :=
  mvL 25 39 v ⨾ NonceStrideMultiply.mult n L ⨾ .prim (.copy 3 24) ⨾
    putW 30 (dummy L m) ⨾ .prim (.copy 31 30) ⨾ stB2 n

def last : Prog 42 := .prim (.copy 1 34) ⨾ keepP [1,2]

theorem flags (n v L m : ℕ) : (init n v L m).LoopFree ∧ (init n v L m).CoinFree :=
  ⟨⟨lf_mvL ..,(NonceStrideMultiply.flags ..).1,trivial,loopFree_putW ..,trivial,lf_stB2 ..⟩,
    cf_seq2 (cf_mvL ..) (cf_seq2 (NonceStrideMultiply.flags ..).2 (cf_seq2 rfl
      (cf_seq2 (coinFree_putW ..) (cf_seq2 rfl (cf_stB2 ..)))))⟩

theorem last_flags : last.LoopFree ∧ last.CoinFree := ⟨⟨trivial,lf_keepP ..⟩,cf_seq2 rfl (cf_keepP ..)⟩

theorem last_run (n j : ℕ) (a b x w : List Bool) : last.run (VR n a b x j w)=lv w [true] := by
  funext i
  simp only [last,run_seq,run_prim,Prim.apply,run_keepP,VR_apply,lv]
  split_ifs <;> simp_all [Function.update_apply,VR_apply]

theorem init_run (n v L m : ℕ) (hcap : 2^v*L≤2^n) (q : List Bool) :
    (init n v L m).run (CTRR.W1 (params v L m) q) =
      VR n (dummy L m) (dummy L m) (NonceStrideMultiply.base n L (q.take v)) 0 [] := by
  let p := params v L m
  let x := q.take v
  have hL : v≤Lq p.msgLens+1 := by simp [p,params,Lq,maxL];omega
  have ht : ((q.take (Lq p.msgLens+1)).take v)=x := by simp [x,List.take_take,Nat.min_eq_left hL]
  have hval : val x < 2^v :=
    (show val x<2^x.length from (NonceStrideMultiply.index x x.length rfl) ▸ (BitString.equivFin x.length (PRF.wordFun x.length x)).isLt).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le ..))
  have room : L*val x<2^n := by
    cases L with
    | zero => simp
    | succ t => exact (Nat.mul_lt_mul_of_pos_left hval (Nat.succ_pos t)).trans_le ((Nat.mul_comm ..) ▸ hcap)
  let u := (mvL (25:Fin 42) 39 v).run (CTRR.W1 p q)
  have h25 : u 25=x := by simp [u,run_mvL (by decide : (25:Fin 42)≠39),CTRR.W1,lv,ht]
  have blank (i : Fin 42) (h : i≠2 ∧ i≠25 ∧ i≠39) : u i=[] := by
    simp [u,run_mvL (by decide : (25:Fin 42)≠39),CTRR.W1,lv,Function.update_apply,h.1,h.2.1,h.2.2]
  have h2 : u 2=[true] := by simp [u,run_mvL (by decide : (25:Fin 42)≠39),CTRR.W1,lv]
  change (NonceStrideMultiply.mult n L ⨾ .prim (.copy 3 24) ⨾ putW 30 (dummy L m) ⨾ .prim (.copy 31 30) ⨾ stB2 n).run u=_
  simp only [run_seq]
  rw [NonceStrideMultiply.run_mult _ _ _ (blank _ (by decide)) (blank _ (by decide))
    (blank _ (by decide)) (blank _ (by decide)) (blank _ (by decide)) (by rw [h25];exact room)]
  simp only [stB2,run_seq,run_prim,Prim.apply,run_putW,run_revN (by decide : (33:Fin 42)≠3),NumberKit.run_emitW]
  have hx : (NonceStrideMultiply.base n L x).length=n := length_toBits ..
  funext i
  rw [run_keepP]
  have h33 := blank 33 (by decide)
  have h40 := blank 40 (by decide)
  simp only [h25,VR_apply,ctrW_zero hx]
  fin_cases i <;> simp [Function.update_apply,h2,h33,h40,
    NonceStrideMultiply.base,length_toBits,x] <;>
    rw [ctrW_zero (length_toBits ..),List.take_of_length_le (length_toBits ..).le]

end Foundations.NonceStrideChallengerTape
