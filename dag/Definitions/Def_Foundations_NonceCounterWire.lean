import Definitions.Def_Foundations_NonceDerivedTape
import Definitions.Def_Foundations_CTR_LoopCostP

namespace Foundations.NonceCounterWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM Cslib

def params (p : Cipher.Params) (v : ℕ) : NonceCipher.Params := ⟨p.secBits,p.keyLen,p.msgLens,v⟩
def iv (d : ℕ) (v : List Bool) := List.replicate d false ++ v

theorem address (v d : ℕ) (x : List Bool) :
    (BitString.equivFin (v+d) (PRF.wordFun _ (iv d x)) : ℕ) = 2^d * (BitString.equivFin v (PRF.wordFun v x) : ℕ) := by
  induction d with
  | zero => simp [iv]
  | succ d ih =>
    have step : PRF.wordFun (v+d+1) (iv (d+1) x) = Fin.cons false (PRF.wordFun (v+d) (iv d x)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [PRF.wordFun,iv,List.replicate_succ]
      · simp [PRF.wordFun,iv,List.replicate_succ,List.getD_cons_succ]
    rw [← Nat.add_assoc v d 1,step,BitString.val_equivFin_cons,ih,pow_succ]
    simp
    ring

def B (p : Cipher.Params) (v d : ℕ) :=
  16*((NonceCipher.paramsWord (params p v)).length+(Cipher.paramsWord p).length+p.keyLen+p.msgLens.sup id+v+d+1)

def route (p : Cipher.Params) (v d : ℕ) : Prog 42 :=
  putW 1 (List.replicate d false) ⨾ mvL 1 12 v ⨾ frmL 2 (B p v d) [1,11] ⨾
  putW 3 (Cipher.paramsWord p) ⨾ frmL 41 (B p v d) [3,10,2]

theorem flags (p : Cipher.Params) (v d : ℕ) : (route p v d).LoopFree ∧ (route p v d).CoinFree := by
  have h := coinFree_putW (1:Fin 42) (List.replicate d false)
  have i := cf_mvL (1:Fin 42) 12 v
  have j := cf_frmL (2:Fin 42) (B p v d) [1,11]
  have k := coinFree_putW (3:Fin 42) (Cipher.paramsWord p)
  have l := cf_frmL (41:Fin 42) (B p v d) [3,10,2]
  simp only [Prog.CoinFree] at *
  simp [route,Prog.LoopFree,Prog.coinFreeB,loopFree_putW,lf_mvL,lf_frmL, *]

noncomputable def prep (p : Cipher.Params) (v d : ℕ) := parseM [9,10,11,12] (route p v d) (B p v d) (B p v d)

theorem prep_run (p : Cipher.Params) (v d : ℕ) (k m x : List Bool) (hk : k.length=p.keyLen)
    (hm : Cipher.IsMsg p m) (hx : x.length=v) :
    (prep p v d).run (encodeTuple [NonceCipher.paramsWord (params p v),k,m,x]) =
      PMF.pure (encodeTuple [Cipher.paramsWord p,k,encodeTuple [iv d x,m]]) := by
  have hl : m.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hm
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by simp [B,hk,hx];omega) (by simp [B,GGM.length_encodeTuple',hk,hx];omega)]
  simp only [route,run_seq,run_putW,run_mvL (by decide : (1:Fin 42) ≠ 12)]
  rw [run_frmL_full 2 (B p v d) [1,11] _ (by decide) (by decide) (by simp [ld,updApp,Function.update_apply,B,hx];omega),
    run_frmL 41 (B p v d) [3,10,2] _ (by decide) (by decide) (by
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',B,hk,hx];omega)]
  simp [iv,ld,updApp,clrL,Function.update_apply,List.take_of_length_le hx.le]

def budget (p : Cipher.Params) (v d : ℕ) := KM*(90*B p v d+3*v+d+(Cipher.paramsWord p).length+80)^2

theorem cost (p : Cipher.Params) (v d : ℕ) : (prep p v d).cost ≤ budget p v d := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [route,pcount,pcount_putW,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil,List.length_replicate]
  omega

theorem det (p : Cipher.Params) (v d : ℕ) : (prep p v d).Deterministic := by
  apply Kit.deterministic_machineC (.prog _) _ 0 41 _
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(flags ..).2⟩

end Foundations.NonceCounterWire
