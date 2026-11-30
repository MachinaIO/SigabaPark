import Definitions.Def_Foundations_NonceCBCChallenge

namespace Foundations.NonceCBCKeyWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open CBCChain CBCI
open NonceSealTape (W)

def params (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) : NonceCipher.Params :=
  ⟨s,F.keyLen+q.keyLen,E.msgLens,F.inLen⟩

def width (p : NonceCipher.Params) (F : PRF.Params) (q : BlockCipher.Params) (L : ℕ) :=
  32*((NonceCipher.paramsWord p).length+(PRF.paramsWord F).length+F.keyLen+q.keyLen+F.inLen+L*q.blockLen+1)

def route (pw : W) (d N : ℕ) : Prog 42 :=
  putW 3 pw ⨾ mvL 8 10 d ⨾ frmL 7 N [3,8,12] ⨾ frmL 41 N [7,10,11]

theorem shape (pw : W) (d N : ℕ) : (route pw d N).LoopFree ∧ (route pw d N).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_mvL ..,lf_frmL ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩

noncomputable def prep (pw : W) (d N : ℕ) := parseM [9,10,11,12] (route pw d N) N N

theorem prelaw (pw pp a k m v : W) (d N : ℕ) (ha : a.length=d)
    (h : (encodeTuple [pp,a++k,m,v]).length≤N) (hh : (encodeTuple [pw,a,v]).length≤N) :
    (prep pw d N).run (encodeTuple [pp,a++k,m,v])=PMF.pure (encodeTuple [encodeTuple [pw,a,v],k,m]) := by
  have h₁ := h
  have h₂ := hh
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at h₁ h₂
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl (by simp;omega) h]
  congr 1
  simp only [route,run_seq,run_putW,run_mvL (by decide : (8:Fin 42)≠10)]
  rw [run_frmL_full 7 N [3,8,12] _ (by decide) (by decide) (by simp [Function.update_apply,ld,updApp,List.take_left' ha];omega)]
  rw [run_frmL_full 41 N [7,10,11] _ (by decide) (by decide) (by simp [clrL,Function.update_apply,ld,updApp,List.take_left' ha,List.drop_left' ha];omega)]
  simp [clrL,Function.update_apply,ld,updApp,List.take_left' ha,List.drop_left' ha]

def preBudget (pw : W) (d N : ℕ) := KM*(100*(N+pw.length+d+1))^2

theorem pre_cost (pw : W) (d N : ℕ) : (prep pw d N).cost≤preBudget pw d N := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [route,pcount,pcount_putW,pcount_mvL,pcount_frmL];omega

noncomputable def packM (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let N := cap p q L
  parseM [3,2,4] (pack enc q N) N N

theorem pack_law (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (iv k m : W)
    (hk : k.length=q.keyLen) (hi : iv.length=q.blockLen) (hm : m.length≤L*q.blockLen) :
    (packM enc p q L).run (encodeTuple [iv,k,m])=PMF.pure (state enc q k iv m []) := by
  obtain ⟨hr,hp,_,hkey,hb,_,hL⟩ := component_bounds p q L
  have h : (encodeTuple [iv,k,m]).length≤cap p q L := by rw [PRFMAC.length_three,cap];omega
  rw [packM,run_parseM _ (by unfold Reserved;decide) _ (pack_shape ..).1 (pack_shape ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> unfold cap <;> omega) h]
  congr 1
  rw [cap,pack_run _ _ _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hp
    (by simp [ld,updApp,hk,hkey]) (by simp [ld,updApp,hi,hb]) (by simp [ld,updApp];omega) (by simp [ld,updApp]) hr]
  simp [ld,updApp]

theorem pack_cost (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :
    (packM enc p q L).cost≤glueBound q (cap p q L) := by
  apply (cost_parseM_le _ (pack_shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  cases enc <;> simp [pack,pcount,pcount_putW,pcount_mvL,pcount_frmL,Prog.nop] <;> omega

end Foundations.NonceCBCKeyWire
