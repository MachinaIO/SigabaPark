import Definitions.Def_Foundations_CTR_CallQueue

/-! # Initial states for the counter-mode loop

Encryption supplies a uniform IV, while decryption reads it from the ciphertext.
Both build the same queue and retain the IV and message as auxiliary data.
-/
namespace Foundations.CTRPad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM

def splitQ (B count : ℕ) : Prog 42 := if count=0 then nop 15 else rdN 15 10 39 B

theorem split_run (B : ℕ) (xs : List (List Bool)) (s : Store 42)
    (hs : s 10=encodeTuple xs) (h15 : s 15=[]) (h39 : s 39=[]) (hb : ∀ w∈xs,w.length<B) :
    run (splitQ B xs.length) s = Function.update (Function.update s 15 (xs.headD [])) 10 (encodeTuple xs.tail) := by
  cases xs with
  | nil => simp [splitQ,← h15,← hs,encodeTuple_nil,Function.update_eq_self] at *
  | cons w ws =>
    simp only [splitQ,List.length_cons,Nat.succ_ne_zero,ite_false,List.headD_cons,List.tail_cons]
    rw [run_rdN (by decide) (by decide) (by decide) w (encodeTuple ws) B s (hs.trans (encodeTuple_cons ..)) h39 (hb _ (by simp)),h15,List.nil_append]

def init (q : PRF.Params) (B count : ℕ) : Prog 42 :=
  .prim (.copy 8 5) ⨾ CTRR.revN 4 8 q.inLen ⨾ putW 13 (CTRR.oneW q.inLen) ⨾
    queueP q B count ⨾ splitQ B count ⨾ frmL 16 B [5,6] ⨾ frmL 41 B [15,16,10,17]

def inP (enc : Bool) (q : PRF.Params) (B count : ℕ) : Prog 42 :=
  (if enc then (.prim (.copy 5 38) ⨾ .prim (.copy 6 3)) else rdL 3 39 B [5,6]) ⨾ init q B count

def budget (p : Cipher.Params) (q : PRF.Params) (count : ℕ) :=
  16*(CTRI.inBd p q + CTRI.auxBd p q + (count+1)*(2*width q+1) + q.inLen + 1)

noncomputable def inM (enc : Bool) (p : Cipher.Params) (q : PRF.Params) (count : ℕ) :=
  let B := budget p q count
  if enc then parseCM [1,2,3] q.inLen (inP true q B count) B B
  else parseM [1,2,3] (inP false q B count) B B

theorem in_shape (enc : Bool) (q : PRF.Params) (B count : ℕ) : (inP enc q B count).LoopFree ∧ (inP enc q B count).CoinFree := by
  have sl : (splitQ B count).LoopFree := by unfold splitQ; split <;> first | exact lf_rdN .. | trivial
  have sc : (splitQ B count).CoinFree := by unfold splitQ; split <;> first | exact cf_rdN .. | rfl
  have a := CTRR.cf_revN 4 8 q.inLen
  have b := coinFree_putW (13 : Fin 42) (CTRR.oneW q.inLen)
  have c := cf_rep 10 (emit_shape q B).2 count
  have d := cf_frmL 16 B [5,6]; have e := cf_frmL 41 B [15,16,10,17]
  have g := cf_rdL (3 : Fin 42) 39 B [5,6]
  constructor
  · refine ⟨?_,trivial,CTRR.lf_revN ..,loopFree_putW ..,lf_rep _ (emit_shape ..).1 _,sl,lf_frmL ..,lf_frmL ..⟩
    cases enc <;> first | exact lf_rdL .. | exact ⟨trivial,trivial⟩
  · simp only [Prog.CoinFree] at *
    cases enc <;> simp [inP,init,queueP,Prog.coinFreeB, *]

theorem init_run (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (s : Store 42) (k x m : List Bool)
    (hk : k.length=q.keyLen) (hx : x.length=q.inLen) (hm : m.length≤CTRI.msgMax p)
    (h2 : s 2=k) (h5 : s 5=x) (h6 : s 6=m)
    (blank : ∀ i ∈ ([4,7,8,9,10,11,12,15,16,17,39,41] : List (Fin 42)), s i=[]) :
    run (init q (budget p q count) count) s 41 =
      WinternitzBatch.state (encodeTuple [x,m]) (CTRI.calls q count k x) [] := by
  let B := budget p q count
  let xs := CTRI.calls q count k x
  have hl : xs.length=count := by simp [xs,CTRI.calls]
  have he : queue q k x 0 count=xs := by simp [queue,xs,CTRI.calls,List.range_eq_range']
  have hg := CTRI.good_calls p q count k x [] hk (by simp)
  have hq : CTRI.XBd q ≤ B := by
    have := Nat.le_mul_of_pos_left (2*width q+1) (Nat.succ_pos count)
    dsimp [B,budget,width] at *; omega
  have ha : (encodeTuple [x,m]).length ≤ CTRI.auxBd p q := by rw [PRFMAC.length_two,CTRI.auxBd,hx]; omega
  have hxs := Glue.length_encodeTuple_le xs (CTRI.XBd q) hg.2.1
  have hxs' := Glue.length_encodeTuple_le xs.tail (CTRI.XBd q) (fun y hy => hg.2.1 _ (List.mem_of_mem_tail hy))
  have hsm : xs.tail.length*(2*CTRI.XBd q+1) ≤ (count+1)*(2*width q+1) := Nat.mul_le_mul (by simp [hl];omega) (by unfold width;omega)
  have hh : (xs.headD []).length ≤ CTRI.XBd q := by
    cases hj : xs with
    | nil => simp
    | cons y ys => exact hg.2.1 y (by change y ∈ xs; rw [hj]; simp)
  simp only [List.headD_eq_head?_getD] at hh
  have b4 := blank 4 (by decide); have b7 := blank 7 (by decide); have b8 := blank 8 (by decide)
  have b9 := blank 9 (by decide); have b10 := blank 10 (by decide); have b11 := blank 11 (by decide)
  have b12 := blank 12 (by decide); have b15 := blank 15 (by decide); have b16 := blank 16 (by decide)
  have b17 := blank 17 (by decide); have b39 := blank 39 (by decide); have b41 := blank 41 (by decide)
  change run (init q B count) s 41=_
  simp only [init,run_seq,run_prim,Prim.apply,run_putW,CTRR.run_revN (by decide : (4 : Fin 42) ≠ 8)]
  rw [queue_run q B count _ k x 0 hk hq (by simp [Function.update_apply,h2])
    (by simp [Function.update_apply,h5,hx,CTRR.ctrW_zero hx,b4,List.take_of_length_le hx.le])
    (by simp) (by intro i hi; simp [clean] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [Function.update_apply,h5,b7,b9,b11,b12,List.drop_eq_nil_of_le hx.le])]
  rw [he,← hl,split_run B xs _ (by simp [Function.update_apply,b10]) (by simp [Function.update_apply,b15])
    (by simp [Function.update_apply,b39]) (fun w hw => by
      have := hg.2.1 w hw; have := Nat.le_mul_of_pos_left (2*width q+1) (Nat.succ_pos count)
      dsimp [B,budget,width] at *;omega)]
  rw [run_frmL_full 16 B [5,6] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [Function.update_apply,h5,h6] <;>
      dsimp [B,budget,CTRI.auxBd] at * <;> omega)]
  rw [run_frmL 41 B [15,16,10,17] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [Function.update_apply,clrL,h5,h6,b16,b17] <;> dsimp [B,budget] at * <;> omega)]
  simp [WinternitzBatch.state,Function.update_apply,clrL,h5,h6,b16,b17,b41,encodeTuple_nil,xs,CTRI.calls]

theorem enc_in (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (k msg : List Bool)
    (hk : k.length=q.keyLen) (hm : msg.length≤CTRI.msgMax p) :
    (inM true p q count).run (encodeTuple [Cipher.paramsWord p,k,msg]) =
      (BitString.uniformList q.inLen).map (fun x =>
        WinternitzBatch.state (encodeTuple [x,msg]) (CTRI.calls q count k x) []) := by
  let B := budget p q count
  have hn : (encodeTuple [Cipher.paramsWord p,k,msg]).length ≤ B := by
    rw [PRFMAC.length_three,hk]; dsimp [B,budget,CTRI.inBd,CTRI.auxBd]; omega
  change (parseCM _ _ _ B B).run _=_
  rw [run_parseCM [1,2,3] (by unfold Reserved; decide) _ _ (in_shape ..).1 (in_shape ..).2
    _ _ _ rfl (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> rw [PRFMAC.length_three] at hn <;> omega) hn]
  apply Probability.PMF.map_congr_on_support
  intro x hx
  simp only [inP,ite_true,run_seq,run_prim,Prim.apply]
  apply init_run p q count _ k x msg hk (BitString.length_of_mem_support_uniformList hx) hm
  all_goals first | intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ld,updApp,Function.update_apply] | simp [ld,updApp,Function.update_apply]

theorem dec_in (p : Cipher.Params) (q : PRF.Params) (count : ℕ) (k x msg : List Bool)
    (hk : k.length=q.keyLen) (hx : x.length=q.inLen) (hm : msg.length≤CTRI.msgMax p) :
    (inM false p q count).run (encodeTuple [Cipher.paramsWord p,k,encodeTuple [x,msg]]) =
      PMF.pure (WinternitzBatch.state (encodeTuple [x,msg]) (CTRI.calls q count k x) []) := by
  let B := budget p q count
  have hn : (encodeTuple [Cipher.paramsWord p,k,encodeTuple [x,msg]]).length ≤ B := by
    rw [PRFMAC.length_three,PRFMAC.length_two,hk,hx]; dsimp [B,budget,CTRI.inBd,CTRI.auxBd]; omega
  change (parseM _ _ B B).run _=_
  rw [run_parseM [1,2,3] (by unfold Reserved; decide) _ (in_shape ..).1 (in_shape ..).2
    _ _ _ rfl (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> rw [PRFMAC.length_three] at hn <;> omega) hn]
  congr 1
  simp only [inP,Bool.false_eq_true,ite_false,run_seq]
  rw [run_rdL (by decide) _ [5,6] [x,msg] [] _ rfl (by decide) (by decide)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> rw [PRFMAC.length_three,PRFMAC.length_two] at hn <;> omega)
    (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])]
  apply init_run p q count _ k x msg hk hx hm
  all_goals first | intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ld,updApp,Function.update_apply] | simp [ld,updApp,Function.update_apply]

end Foundations.CTRPad
