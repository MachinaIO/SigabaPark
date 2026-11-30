import Definitions.Def_Foundations_CBC_LoopImpl
import Definitions.Def_Foundations_CTR_PadInput

/-! # Table-free CBC round programs
The remaining message, chaining value, accumulated output, and key accompany
each framed primitive call. Once the message is exhausted, the public loop's
remaining iterations leave the state unchanged.
-/
namespace Foundations.CBCChain
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI

def query (enc : Bool) (n : ℕ) (prev rest : List Bool) :=
  if rest=[] then prev else if enc then OTP.xorWord (rest.take n) prev else rest.take n

def state (enc : Bool) (q : BlockCipher.Params) (k prev rest acc : List Bool) :=
  encodeTuple [encodeTuple [pwB q,k,query enc q.blockLen prev rest],k,prev,rest,acc]

def room (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  (pwB q).length+(Cipher.paramsWord p).length+q.keyLen+(L+1)*(q.blockLen+1)+1

def cap (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) := 48*room p q L

def pack (enc : Bool) (q : BlockCipher.Params) (B : ℕ) : Prog 42 :=
  putW 7 (pwB q) ⨾ .prim (.copy 8 2) ⨾ .prim (.copy 9 4) ⨾ mvL 10 9 q.blockLen ⨾
  .ifBlank 4 (.prim (.copy 10 3)) (if enc then .prim (.carry OTP.xorOp 10 3) else nop 10) ⨾
    frmL 11 B [7,8,10] ⨾ frmL 41 B [11,2,3,4,5]

theorem pack_shape (e : Bool) (q : BlockCipher.Params) (B : ℕ) : (pack e q B).LoopFree ∧ (pack e q B).CoinFree := by
  have a := coinFree_putW (7 : Fin 42) (pwB q);have b := cf_mvL (10 : Fin 42) 9 q.blockLen
  have c := cf_frmL 11 B [7,8,10];have d := cf_frmL 41 B [11,2,3,4,5]
  constructor
  · cases e <;> exact ⟨loopFree_putW ..,trivial,trivial,lf_mvL ..,⟨trivial,trivial⟩,lf_frmL ..,lf_frmL ..⟩
  · simp only [Prog.CoinFree] at *; cases e <;> simp [pack,Prog.coinFreeB,Prog.nop, *]

theorem pack_run (e : Bool) (q : BlockCipher.Params) (R : ℕ) (s : Store 42)
    (h10 : s 10=[]) (h11 : s 11=[]) (h41 : s 41=[])
    (hp : (pwB q).length≤R) (hk : (s 2).length≤R) (hv : (s 3).length≤R)
    (hm : (s 4).length≤R) (ha : (s 5).length≤R) (hR : 0<R) :
    run (pack e q (48*R)) s 41 = state e q (s 2) (s 3) (s 4) (s 5) := by
  simp only [pack,run_seq,run_putW,run_prim,Prim.apply,run_mvL (by decide : (10 : Fin 42)≠9),run_ifBlank]
  by_cases h : s 4 = [] <;> cases e <;>
    simp only [Function.update_apply] <;> simp (config := {decide := true}) only [if_pos,if_neg,Bool.false_eq_true,ite_true,ite_false,h,run_prim,Prim.apply,run_nop] <;>
    rw [run_frmL_full 11 _ [7,8,10] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [Function.update_apply,h,h10,length_carryOp] <;> omega)] <;>
    rw [run_frmL 41 _ [11,2,3,4,5] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;>
        simp [Function.update_apply,clrL,h,h10,h11,length_carryOp,PRFMAC.length_three] <;> omega)] <;>
    simp [state,query,Function.update_apply,clrL,h,h10,h11,h41,OTP.xorWord]

def active (e : Bool) (n B : ℕ) : Prog 42 :=
  mvL 12 4 n ⨾ rdN 13 1 39 B ⨾
  (if e then .prim (.copy 3 13) else .prim (.carry OTP.xorOp 13 3) ⨾ .prim (.copy 3 12)) ⨾
  mvL 5 13 n

def stepP (e : Bool) (q : BlockCipher.Params) (B : ℕ) : Prog 42 :=
  .ifBlank 4 (nop 4) (active e q.blockLen B) ⨾ pack e q B

def fields : List (Fin 42) := [1,2,3,4,5]

noncomputable def stepM (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  parseM fields (stepP e q B) B B

theorem step_shape (e : Bool) (q : BlockCipher.Params) (B : ℕ) : (stepP e q B).LoopFree ∧ (stepP e q B).CoinFree := by
  have a := cf_mvL (12 : Fin 42) 4 q.blockLen; have b := cf_rdN (13 : Fin 42) 1 39 B
  have c := cf_mvL (5 : Fin 42) 13 q.blockLen; have d := (pack_shape e q B).2
  constructor
  · cases e <;> refine ⟨⟨trivial,lf_mvL ..,lf_rdN ..,?_,lf_mvL ..⟩,(pack_shape ..).1⟩
    · exact ⟨trivial,trivial⟩
    · trivial
  · simp only [Prog.CoinFree] at *; cases e <;> simp [stepP,active,Prog.nop,Prog.coinFreeB, *]

theorem step_run (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k prev rest acc y : List Bool) (hk : k.length=q.keyLen) (hv : prev.length=q.blockLen)
    (hy : y.length=q.blockLen) (hm : rest.length ≤ L*q.blockLen)
    (ha : acc.length+(if rest=[] then 0 else q.blockLen) ≤ (L+1)*q.blockLen) :
    (stepM e p q L).run (encodeTuple [MultiTapeTM.frame y,k,prev,rest,acc]) =
      PMF.pure (if rest=[] then state e q k prev rest acc else
        state e q k (if e then y else rest.take q.blockLen) (rest.drop q.blockLen)
          (acc++(if e then y else OTP.xorWord y prev))) := by
  let R := room p q L
  have hr : 0<R := by dsimp [R,room];omega
  have H : (L+1)*q.blockLen + q.blockLen ≤ 2*R := by dsimp [R,room];nlinarith
  have hp : (pwB q).length ≤ R := by dsimp [R,room];omega
  have hb : q.blockLen ≤ R := by dsimp [R,room];nlinarith
  have hn : (L+1)*q.blockLen ≤ R := by dsimp [R,room];nlinarith
  have hkm : k.length ≤ R := by dsimp [R,room];omega
  have hm' : rest.length ≤ R := by nlinarith
  have ha' : acc.length ≤ R := by omega
  have hi : (encodeTuple [MultiTapeTM.frame y,k,prev,rest,acc]).length ≤ cap p q L := by
    change _ ≤ 48*R;simp [GGM.length_encodeTuple',length_frame];omega
  rw [stepM,run_parseM _ (by unfold fields Reserved;decide) _ (step_shape ..).1 (step_shape ..).2 _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl|rfl|rfl <;> change _ < 48*R <;> first | omega | rw [length_frame]; omega) hi]
  congr 1
  change run (stepP e q (48*R)) _ 41 = _
  have hs4 : ld fields [MultiTapeTM.frame y,k,prev,rest,acc] 4 = rest := by simp [fields,ld,updApp]
  by_cases h : rest=[]
  · subst rest; simp only [stepP,run_seq,run_ifBlank,hs4,ite_true,run_nop]
    rw [pack_run e q R _ (by simp [fields,ld,updApp]) (by simp [fields,ld,updApp]) (by simp [fields,ld,updApp]) hp (by simpa [fields,ld,updApp] using hkm) (by simpa [fields,ld,updApp,hv] using hb) (by simp [fields,ld,updApp]) (by simpa [fields,ld,updApp] using ha') hr]
    simp [fields,ld,updApp]
  · rw [if_neg h]; simp only [stepP,run_seq,run_ifBlank,hs4,if_neg h,
      active,run_mvL (by decide : (12 : Fin 42) ≠ 4)]
    rw [run_rdN (by decide) (by decide) (by decide) y [] _ _ (by simp [fields,ld,updApp,Function.update_apply])
      (by simp [fields,ld,updApp,Function.update_apply]) (by change _ < 48*R;omega)]
    have hy' : (OTP.xorWord y prev).length = q.blockLen := by simp [hy]
    change ((carryOp OTP.xorOp y prev).2).length = q.blockLen at hy'
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_seq,run_prim,Prim.apply,run_mvL (by decide : (5 : Fin 42) ≠ 13)] <;>
      rw [pack_run _ _ R _ (by simp [fields,ld,updApp,Function.update_apply]) (by simp [fields,ld,updApp,Function.update_apply])
        (by simp [fields,ld,updApp,Function.update_apply]) hp (by simpa [fields,ld,updApp,Function.update_apply] using hkm)
        (by simp [fields,ld,updApp,Function.update_apply,hy];omega)
        (by simp [fields,ld,updApp,Function.update_apply];omega)
        (by simp [fields,ld,updApp,Function.update_apply,length_carryOp,hy];simp [h] at ha;omega) hr] <;>
      simp [fields,ld,updApp,Function.update_apply,OTP.xorWord,List.take_of_length_le hy.le,List.take_of_length_le hy'.le]

end Foundations.CBCChain
